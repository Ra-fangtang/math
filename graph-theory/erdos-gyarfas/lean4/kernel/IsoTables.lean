import IsoMap
open SimpleGraph
open scoped Classical
namespace EG.Pieces
variable {V : Type*} [DecidableEq V]
variable {E F : Edges V} {a b c x : V} {i j k : ℕ} {s : Row}

/- Every equality tab_* below is a closed computation on the original adjacency
list. The following draw_* theorem transports it to arbitrary ambient labels. -/
set_option maxHeartbeats 1000000
theorem tab_x100 : table .x100 =
    xCore 7 1 2 3 4 5 6 ∪ line 0 7 := by
  decide +kernel

theorem draw_x100 (L : Extended SX 1 0 0 E a b c) :
    Draw E a b c 5 := by
  obtain ⟨p,q,r₀,M,B,_,h1,h2,rfl⟩ := L
  have eq1 := h1 rfl
  subst q
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨u,v,w,h,rfl⟩ := B.core
  let f := assign .x100 #[a,b,c,u,v,w,h,p] rfl
  refine ⟨.x100,rfl,f,rfl,?_⟩
  rw [tab_x100]
  map_lines

theorem tab_x110 : table .x110 =
    xCore 7 8 2 3 4 5 6 ∪ line 0 7 ∪ line 1 8 := by
  decide +kernel

theorem draw_x110 (L : Extended SX 1 1 0 E a b c) :
    Draw E a b c 6 := by
  obtain ⟨p,q,r₀,M,B,_,_,h2,rfl⟩ := L
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨u,v,w,h,rfl⟩ := B.core
  let f := assign .x110 #[a,b,c,u,v,w,h,p,q] rfl
  refine ⟨.x110,rfl,f,rfl,?_⟩
  rw [tab_x110]
  map_lines

theorem tab_x111 : table .x111 =
    xCore 7 8 9 3 4 5 6 ∪ line 0 7 ∪ line 1 8 ∪ line 2 9 := by
  decide +kernel

theorem draw_x111 (L : Extended SX 1 1 1 E a b c) :
    Draw E a b c 7 := by
  obtain ⟨p,q,r₀,M,B,_,_,_,rfl⟩ := L
  obtain ⟨u,v,w,h,rfl⟩ := B.core
  let f := assign .x111 #[a,b,c,u,v,w,h,p,q,r₀] rfl
  refine ⟨.x111,rfl,f,rfl,?_⟩
  rw [tab_x111]
  map_lines

theorem tab_y000 : table .y000 =
    doubleTri 0 1 2 3 4 5 6 := by
  decide +kernel

theorem draw_y000 (L : Extended SY 0 0 0 E a b c) :
    Draw E a b c 4 := by
  obtain ⟨p,q,r₀,M,B,h0,h1,h2,rfl⟩ := L
  have eq0 := h0 rfl
  subst p
  have eq1 := h1 rfl
  subst q
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨u,v,w,h,rfl⟩ := B
  let f := assign .y000 #[a,b,c,u,v,w,h] rfl
  refine ⟨.y000,rfl,f,rfl,?_⟩
  rw [tab_y000]
  map_lines

theorem tab_y010 : table .y010 =
    doubleTri 0 7 2 3 4 5 6 ∪ line 1 7 := by
  decide +kernel

theorem draw_y010 (L : Extended SY 0 1 0 E a b c) :
    Draw E a b c 5 := by
  obtain ⟨p,q,r₀,M,B,h0,_,h2,rfl⟩ := L
  have eq0 := h0 rfl
  subst p
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨u,v,w,h,rfl⟩ := B
  let f := assign .y010 #[a,b,c,u,v,w,h,q] rfl
  refine ⟨.y010,rfl,f,rfl,?_⟩
  rw [tab_y010]
  map_lines

theorem tab_y011 : table .y011 =
    doubleTri 0 7 8 3 4 5 6 ∪ line 1 7 ∪ line 2 8 := by
  decide +kernel

theorem draw_y011 (L : Extended SY 0 1 1 E a b c) :
    Draw E a b c 6 := by
  obtain ⟨p,q,r₀,M,B,h0,_,_,rfl⟩ := L
  have eq0 := h0 rfl
  subst p
  obtain ⟨u,v,w,h,rfl⟩ := B
  let f := assign .y011 #[a,b,c,u,v,w,h,q,r₀] rfl
  refine ⟨.y011,rfl,f,rfl,?_⟩
  rw [tab_y011]
  map_lines

theorem tab_y100 : table .y100 =
    doubleTri 7 1 2 3 4 5 6 ∪ line 0 7 := by
  decide +kernel

theorem draw_y100 (L : Extended SY 1 0 0 E a b c) :
    Draw E a b c 5 := by
  obtain ⟨p,q,r₀,M,B,_,h1,h2,rfl⟩ := L
  have eq1 := h1 rfl
  subst q
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨u,v,w,h,rfl⟩ := B
  let f := assign .y100 #[a,b,c,u,v,w,h,p] rfl
  refine ⟨.y100,rfl,f,rfl,?_⟩
  rw [tab_y100]
  map_lines

theorem tab_y110 : table .y110 =
    doubleTri 7 8 2 3 4 5 6 ∪ line 0 7 ∪ line 1 8 := by
  decide +kernel

theorem draw_y110 (L : Extended SY 1 1 0 E a b c) :
    Draw E a b c 6 := by
  obtain ⟨p,q,r₀,M,B,_,_,h2,rfl⟩ := L
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨u,v,w,h,rfl⟩ := B
  let f := assign .y110 #[a,b,c,u,v,w,h,p,q] rfl
  refine ⟨.y110,rfl,f,rfl,?_⟩
  rw [tab_y110]
  map_lines

theorem tab_y111 : table .y111 =
    doubleTri 7 8 9 3 4 5 6 ∪ line 0 7 ∪ line 1 8 ∪ line 2 9 := by
  decide +kernel

theorem draw_y111 (L : Extended SY 1 1 1 E a b c) :
    Draw E a b c 7 := by
  obtain ⟨p,q,r₀,M,B,_,_,_,rfl⟩ := L
  obtain ⟨u,v,w,h,rfl⟩ := B
  let f := assign .y111 #[a,b,c,u,v,w,h,p,q,r₀] rfl
  refine ⟨.y111,rfl,f,rfl,?_⟩
  rw [tab_y111]
  map_lines

theorem tab_z000 : table .z000 =
    zCore 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 := by
  decide +kernel

theorem draw_z000 (L : Extended SZ 0 0 0 E a b c) :
    Draw E a b c 12 := by
  obtain ⟨p,q,r₀,M,B,h0,h1,h2,rfl⟩ := L
  have eq0 := h0 rfl
  subst p
  have eq1 := h1 rfl
  subst q
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨l,r,d,e,u,v,l',r',d',e',u',v',rfl⟩ := B.core
  let f := assign .z000 #[a,b,c,l,r,d,e,u,v,l',r',d',e',u',v'] rfl
  refine ⟨.z000,rfl,f,rfl,?_⟩
  rw [tab_z000]
  map_lines

theorem tab_z010 : table .z010 =
    zCore 0 15 2 3 4 5 6 7 8 9 10 11 12 13 14 ∪ line 1 15 := by
  decide +kernel

theorem draw_z010 (L : Extended SZ 0 1 0 E a b c) :
    Draw E a b c 13 := by
  obtain ⟨p,q,r₀,M,B,h0,_,h2,rfl⟩ := L
  have eq0 := h0 rfl
  subst p
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨l,r,d,e,u,v,l',r',d',e',u',v',rfl⟩ := B.core
  let f := assign .z010 #[a,b,c,l,r,d,e,u,v,l',r',d',e',u',v',q] rfl
  refine ⟨.z010,rfl,f,rfl,?_⟩
  rw [tab_z010]
  map_lines

theorem tab_z011 : table .z011 =
    zCore 0 15 16 3 4 5 6 7 8 9 10 11 12 13 14 ∪ line 1 15 ∪ line 2 16 := by
  decide +kernel

theorem draw_z011 (L : Extended SZ 0 1 1 E a b c) :
    Draw E a b c 14 := by
  obtain ⟨p,q,r₀,M,B,h0,_,_,rfl⟩ := L
  have eq0 := h0 rfl
  subst p
  obtain ⟨l,r,d,e,u,v,l',r',d',e',u',v',rfl⟩ := B.core
  let f := assign .z011 #[a,b,c,l,r,d,e,u,v,l',r',d',e',u',v',q,r₀] rfl
  refine ⟨.z011,rfl,f,rfl,?_⟩
  rw [tab_z011]
  map_lines

theorem tab_z100 : table .z100 =
    zCore 15 1 2 3 4 5 6 7 8 9 10 11 12 13 14 ∪ line 0 15 := by
  decide +kernel

theorem draw_z100 (L : Extended SZ 1 0 0 E a b c) :
    Draw E a b c 13 := by
  obtain ⟨p,q,r₀,M,B,_,h1,h2,rfl⟩ := L
  have eq1 := h1 rfl
  subst q
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨l,r,d,e,u,v,l',r',d',e',u',v',rfl⟩ := B.core
  let f := assign .z100 #[a,b,c,l,r,d,e,u,v,l',r',d',e',u',v',p] rfl
  refine ⟨.z100,rfl,f,rfl,?_⟩
  rw [tab_z100]
  map_lines

theorem tab_z110 : table .z110 =
    zCore 15 16 2 3 4 5 6 7 8 9 10 11 12 13 14 ∪ line 0 15 ∪ line 1 16 := by
  decide +kernel

theorem draw_z110 (L : Extended SZ 1 1 0 E a b c) :
    Draw E a b c 14 := by
  obtain ⟨p,q,r₀,M,B,_,_,h2,rfl⟩ := L
  have eq2 := h2 rfl
  subst r₀
  obtain ⟨l,r,d,e,u,v,l',r',d',e',u',v',rfl⟩ := B.core
  let f := assign .z110 #[a,b,c,l,r,d,e,u,v,l',r',d',e',u',v',p,q] rfl
  refine ⟨.z110,rfl,f,rfl,?_⟩
  rw [tab_z110]
  map_lines

theorem tab_z111 : table .z111 =
    zCore 15 16 17 3 4 5 6 7 8 9 10 11 12 13 14 ∪ line 0 15 ∪ line 1 16 ∪ line 2 17 := by
  decide +kernel

theorem draw_z111 (L : Extended SZ 1 1 1 E a b c) :
    Draw E a b c 15 := by
  obtain ⟨p,q,r₀,M,B,_,_,_,rfl⟩ := L
  obtain ⟨l,r,d,e,u,v,l',r',d',e',u',v',rfl⟩ := B.core
  let f := assign .z111 #[a,b,c,l,r,d,e,u,v,l',r',d',e',u',v',p,q,r₀] rfl
  refine ⟨.z111,rfl,f,rfl,?_⟩
  rw [tab_z111]
  map_lines

end EG.Pieces
