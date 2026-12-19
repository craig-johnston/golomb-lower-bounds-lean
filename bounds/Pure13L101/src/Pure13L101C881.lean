import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step126944 : Forces 13 101 11 [1,3,0,0,6,8,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step126945 : Forces 13 101 11 [1,3,10,0,6,8,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step201194 : Forces 13 101 12 [1,3,0,10,6,8,5,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step201195 : Forces 13 101 12 [1,3,11,10,6,8,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step201196 : Forces 13 101 12 [1,3,0,10,6,8,5,11,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step291492 : Forces 13 101 13 [1,3,0,10,6,8,5,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291493 : Forces 13 101 13 [1,3,12,10,6,8,5,0,11,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step436646 : Forces 13 101 16 [1,3,0,10,6,8,5,12,11,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436647 : Forces 13 101 16 [1,3,15,10,6,8,5,12,11,0,7,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step436648 : Forces 13 101 16 [1,3,0,10,6,8,5,12,11,15,7,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step414792 : Forces 13 101 15 [1,3,0,10,6,8,5,12,11,0,7,2] [] Required := by
  refine splitGap ?_ step436646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370357 : Forces 13 101 14 [1,3,0,10,6,8,5,12,11,0,7,2] [] Required := by
  refine advance 4 6 ?_ step414792
  decide +kernel

theorem step291494 : Forces 13 101 13 [1,3,0,10,6,8,5,12,11,0,7,2] [] Required := by
  refine advance 5 7 ?_ step370357
  decide +kernel

theorem step291495 : Forces 13 101 13 [1,3,0,10,6,8,5,0,11,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step201197 : Forces 13 101 12 [1,3,0,10,6,8,5,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step291492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291494⟩, True.intro⟩, step291495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291496 : Forces 13 101 13 [1,3,0,10,6,8,5,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step291497 : Forces 13 101 13 [1,3,12,10,6,8,5,0,0,11,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step291498 : Forces 13 101 13 [1,3,0,10,6,8,5,12,0,11,7,2] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step436649 : Forces 13 101 16 [1,3,0,10,6,8,5,0,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436650 : Forces 13 101 16 [1,3,15,10,6,8,5,0,12,11,7,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step436651 : Forces 13 101 16 [1,3,0,10,6,8,5,15,12,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step414793 : Forces 13 101 15 [1,3,0,10,6,8,5,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step436649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370358 : Forces 13 101 14 [1,3,0,10,6,8,5,0,12,11,7,2] [] Required := by
  refine advance 4 6 ?_ step414793
  decide +kernel

theorem step291499 : Forces 13 101 13 [1,3,0,10,6,8,5,0,12,11,7,2] [] Required := by
  refine advance 5 7 ?_ step370358
  decide +kernel

theorem step201198 : Forces 13 101 12 [1,3,0,10,6,8,5,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step291496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291498⟩, step291499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126946 : Forces 13 101 11 [1,3,0,10,6,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step201194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201196⟩, step201197⟩, step201198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201199 : Forces 13 101 12 [1,3,0,0,6,8,5,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step201200 : Forces 13 101 12 [1,3,11,0,6,8,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step291500 : Forces 13 101 13 [1,3,0,11,6,8,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291501 : Forces 13 101 13 [1,3,12,11,6,8,5,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step291502 : Forces 13 101 13 [1,3,0,11,6,8,5,10,12,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x19314918a40c51c528c3c718838c2),(1333,p 0x5294)] ?_
  decide +kernel

theorem step291503 : Forces 13 101 13 [1,3,0,11,6,8,5,10,0,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step201201 : Forces 13 101 12 [1,3,0,11,6,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step291500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291502⟩, step291503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291504 : Forces 13 101 13 [1,3,0,0,6,8,5,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step291505 : Forces 13 101 13 [1,3,12,0,6,8,5,10,11,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step291506 : Forces 13 101 13 [1,3,0,12,6,8,5,10,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step291507 : Forces 13 101 13 [1,3,0,0,6,8,5,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step201202 : Forces 13 101 12 [1,3,0,0,6,8,5,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step291504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291505⟩, step291506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201203 : Forces 13 101 12 [1,3,0,0,6,8,5,10,0,11,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step126947 : Forces 13 101 11 [1,3,0,0,6,8,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step201199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201200⟩, step201201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201202⟩, step201203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201204 : Forces 13 101 12 [1,3,0,0,6,8,5,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step201205 : Forces 13 101 12 [1,3,11,0,6,8,5,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step291508 : Forces 13 101 13 [1,3,0,11,6,8,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291509 : Forces 13 101 13 [1,3,12,11,6,8,5,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step291510 : Forces 13 101 13 [1,3,0,11,6,8,5,12,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step291511 : Forces 13 101 13 [1,3,0,11,6,8,5,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step201206 : Forces 13 101 12 [1,3,0,11,6,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step291508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291510⟩, True.intro⟩, step291511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291512 : Forces 13 101 13 [1,3,0,0,6,8,5,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step291513 : Forces 13 101 13 [1,3,12,0,6,8,5,11,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step291514 : Forces 13 101 13 [1,3,0,12,6,8,5,11,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step291515 : Forces 13 101 13 [1,3,0,0,6,8,5,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step201207 : Forces 13 101 12 [1,3,0,0,6,8,5,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step291512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291513⟩, step291514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291516 : Forces 13 101 13 [1,3,0,0,6,8,5,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step291517 : Forces 13 101 13 [1,3,12,0,6,8,5,0,10,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step291518 : Forces 13 101 13 [1,3,0,12,6,8,5,0,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step291519 : Forces 13 101 13 [1,3,0,0,6,8,5,12,10,11,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xb1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step201208 : Forces 13 101 12 [1,3,0,0,6,8,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step291516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291517⟩, step291518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126948 : Forces 13 101 11 [1,3,0,0,6,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step201204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201205⟩, step201206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201207⟩, True.intro⟩, step201208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126949 : Forces 13 101 11 [1,3,0,0,6,8,5,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step69701 : Forces 13 101 10 [1,3,0,0,6,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step126944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126945⟩, step126946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126947⟩, step126948⟩, step126949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32584 : Forces 13 101 9 [1,3,0,0,6,8,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69701
  decide +kernel

theorem step126950 : Forces 13 101 11 [1,3,0,0,6,0,5,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step126951 : Forces 13 101 11 [1,3,10,0,6,0,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step201209 : Forces 13 101 12 [1,3,0,10,6,0,5,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step201210 : Forces 13 101 12 [1,3,11,10,6,0,5,8,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0xcaa4a50252722398a),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step201211 : Forces 13 101 12 [1,3,0,10,6,11,5,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step291520 : Forces 13 101 13 [1,3,0,10,6,0,5,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291521 : Forces 13 101 13 [1,3,12,10,6,0,5,8,11,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step414794 : Forces 13 101 15 [1,3,0,10,6,12,5,8,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414795 : Forces 13 101 15 [1,3,14,10,6,12,5,8,11,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step414796 : Forces 13 101 15 [1,3,0,10,6,12,5,8,11,14,7,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step370359 : Forces 13 101 14 [1,3,0,10,6,12,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step414794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291522 : Forces 13 101 13 [1,3,0,10,6,12,5,8,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370359
  decide +kernel

theorem step291523 : Forces 13 101 13 [1,3,0,10,6,0,5,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step201212 : Forces 13 101 12 [1,3,0,10,6,0,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step291520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291521⟩, True.intro⟩, True.intro⟩, step291522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291524 : Forces 13 101 13 [1,3,0,10,6,0,5,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step291525 : Forces 13 101 13 [1,3,12,10,6,0,5,8,0,11,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step291526 : Forces 13 101 13 [1,3,0,10,6,12,5,8,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step291527 : Forces 13 101 13 [1,3,0,10,6,0,5,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201213 : Forces 13 101 12 [1,3,0,10,6,0,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step291524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291525⟩, True.intro⟩, True.intro⟩, step291526⟩, True.intro⟩, True.intro⟩, step291527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126952 : Forces 13 101 11 [1,3,0,10,6,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step201209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201210⟩, True.intro⟩, True.intro⟩, step201211⟩, True.intro⟩, True.intro⟩, step201212⟩, step201213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201214 : Forces 13 101 12 [1,3,0,0,6,10,5,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step201215 : Forces 13 101 12 [1,3,11,0,6,10,5,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step291528 : Forces 13 101 13 [1,3,0,11,6,10,5,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step291529 : Forces 13 101 13 [1,3,12,11,6,10,5,8,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step414797 : Forces 13 101 15 [1,3,0,11,6,10,5,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414798 : Forces 13 101 15 [1,3,14,11,6,10,5,8,12,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step414799 : Forces 13 101 15 [1,3,0,11,6,10,5,8,12,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step370360 : Forces 13 101 14 [1,3,0,11,6,10,5,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step414797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291530 : Forces 13 101 13 [1,3,0,11,6,10,5,8,12,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370360
  decide +kernel

theorem step291531 : Forces 13 101 13 [1,3,0,11,6,10,5,8,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step201216 : Forces 13 101 12 [1,3,0,11,6,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step291528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291530⟩, step291531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291532 : Forces 13 101 13 [1,3,0,0,6,10,5,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step291533 : Forces 13 101 13 [1,3,12,0,6,10,5,8,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step414800 : Forces 13 101 15 [1,3,0,12,6,10,5,8,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step414801 : Forces 13 101 15 [1,3,14,12,6,10,5,8,11,0,7,2] [] Required := by
  refine collision 1 4 4 8 29 ?_
  decide +kernel

theorem step414802 : Forces 13 101 15 [1,3,0,12,6,10,5,8,11,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step370361 : Forces 13 101 14 [1,3,0,12,6,10,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step414800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step414801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step414802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291534 : Forces 13 101 13 [1,3,0,12,6,10,5,8,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step370361
  decide +kernel

theorem step291535 : Forces 13 101 13 [1,3,0,0,6,10,5,8,11,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step201217 : Forces 13 101 12 [1,3,0,0,6,10,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step291532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291533⟩, step291534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291536 : Forces 13 101 13 [1,3,0,0,6,10,5,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step291537 : Forces 13 101 13 [1,3,12,0,6,10,5,8,0,11,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step291538 : Forces 13 101 13 [1,3,0,12,6,10,5,8,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step291539 : Forces 13 101 13 [1,3,0,0,6,10,5,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201218 : Forces 13 101 12 [1,3,0,0,6,10,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step291536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291537⟩, step291538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126953 : Forces 13 101 11 [1,3,0,0,6,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step201214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201215⟩, step201216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201217⟩, step201218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201219 : Forces 13 101 12 [1,3,0,0,6,0,5,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step291540 : Forces 13 101 13 [1,3,11,0,6,0,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step291541 : Forces 13 101 13 [1,3,11,12,6,0,5,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step291542 : Forces 13 101 13 [1,3,11,0,6,12,5,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step446011 : Forces 13 101 17 [1,3,11,0,6,0,5,8,10,12,7,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446012 : Forces 13 101 17 [1,3,11,16,6,0,5,8,10,12,7,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step446013 : Forces 13 101 17 [1,3,11,0,6,16,5,8,10,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step436652 : Forces 13 101 16 [1,3,11,0,6,0,5,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step446011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446012⟩, True.intro⟩, step446013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414803 : Forces 13 101 15 [1,3,11,0,6,0,5,8,10,12,7,2] [] Required := by
  refine advance 0 3 ?_ step436652
  decide +kernel

theorem step370362 : Forces 13 101 14 [1,3,11,0,6,0,5,8,10,12,7,2] [] Required := by
  refine advance 1 3 ?_ step414803
  decide +kernel

theorem step291543 : Forces 13 101 13 [1,3,11,0,6,0,5,8,10,12,7,2] [] Required := by
  refine advance 6 8 ?_ step370362
  decide +kernel

theorem step201220 : Forces 13 101 12 [1,3,11,0,6,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step291540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291541⟩, True.intro⟩, step291542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291544 : Forces 13 101 13 [1,3,0,11,6,0,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291545 : Forces 13 101 13 [1,3,12,11,6,0,5,8,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step291546 : Forces 13 101 13 [1,3,0,11,6,12,5,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step291547 : Forces 13 101 13 [1,3,0,11,6,0,5,8,10,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step201221 : Forces 13 101 12 [1,3,0,11,6,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step291544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291545⟩, True.intro⟩, True.intro⟩, step291546⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291548 : Forces 13 101 13 [1,3,0,0,6,11,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step291549 : Forces 13 101 13 [1,3,12,0,6,11,5,8,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step291550 : Forces 13 101 13 [1,3,0,12,6,11,5,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step291551 : Forces 13 101 13 [1,3,0,0,6,11,5,8,10,12,7,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step201222 : Forces 13 101 12 [1,3,0,0,6,11,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step291548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291549⟩, step291550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201223 : Forces 13 101 12 [1,3,0,0,6,0,5,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step126954 : Forces 13 101 11 [1,3,0,0,6,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step201219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201220⟩, step201221⟩, True.intro⟩, step201222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201224 : Forces 13 101 12 [1,3,0,0,6,0,5,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step291552 : Forces 13 101 13 [1,3,11,0,6,0,5,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step291553 : Forces 13 101 13 [1,3,11,12,6,0,5,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step291554 : Forces 13 101 13 [1,3,11,0,6,12,5,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step446014 : Forces 13 101 17 [1,3,11,0,6,0,5,8,12,10,7,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446015 : Forces 13 101 17 [1,3,11,16,6,0,5,8,12,10,7,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step446016 : Forces 13 101 17 [1,3,11,0,6,16,5,8,12,10,7,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step436653 : Forces 13 101 16 [1,3,11,0,6,0,5,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step446014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446015⟩, True.intro⟩, step446016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414804 : Forces 13 101 15 [1,3,11,0,6,0,5,8,12,10,7,2] [] Required := by
  refine advance 0 3 ?_ step436653
  decide +kernel

theorem step370363 : Forces 13 101 14 [1,3,11,0,6,0,5,8,12,10,7,2] [] Required := by
  refine advance 1 3 ?_ step414804
  decide +kernel

theorem step291555 : Forces 13 101 13 [1,3,11,0,6,0,5,8,12,10,7,2] [] Required := by
  refine advance 6 8 ?_ step370363
  decide +kernel

theorem step201225 : Forces 13 101 12 [1,3,11,0,6,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step291552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291553⟩, True.intro⟩, step291554⟩, True.intro⟩, True.intro⟩, step291555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201226 : Forces 13 101 12 [1,3,0,11,6,0,5,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step201227 : Forces 13 101 12 [1,3,0,0,6,11,5,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step201228 : Forces 13 101 12 [1,3,0,0,6,0,5,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126955 : Forces 13 101 11 [1,3,0,0,6,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step201224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201225⟩, step201226⟩, True.intro⟩, step201227⟩, True.intro⟩, True.intro⟩, step201228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69702 : Forces 13 101 10 [1,3,0,0,6,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step126950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126951⟩, step126952⟩, True.intro⟩, step126953⟩, True.intro⟩, True.intro⟩, step126954⟩, step126955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32585 : Forces 13 101 9 [1,3,0,0,6,0,5,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69702
  decide +kernel

theorem step126956 : Forces 13 101 11 [1,3,0,0,6,0,5,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201229 : Forces 13 101 12 [1,3,10,0,6,0,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step201230 : Forces 13 101 12 [1,3,10,11,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step291556 : Forces 13 101 13 [1,3,10,0,6,11,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step291557 : Forces 13 101 13 [1,3,10,12,6,11,5,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step291558 : Forces 13 101 13 [1,3,10,0,6,11,5,12,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step436654 : Forces 13 101 16 [1,3,10,0,6,11,5,0,8,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436655 : Forces 13 101 16 [1,3,10,15,6,11,5,0,8,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step436656 : Forces 13 101 16 [1,3,10,0,6,11,5,15,8,12,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step414805 : Forces 13 101 15 [1,3,10,0,6,11,5,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step436654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370364 : Forces 13 101 14 [1,3,10,0,6,11,5,0,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step414805
  decide +kernel

theorem step291559 : Forces 13 101 13 [1,3,10,0,6,11,5,0,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step370364
  decide +kernel

theorem step201231 : Forces 13 101 12 [1,3,10,0,6,11,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step291556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291558⟩, True.intro⟩, step291559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291560 : Forces 13 101 13 [1,3,10,0,6,0,5,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step436657 : Forces 13 101 16 [1,3,10,12,6,0,5,11,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step436658 : Forces 13 101 16 [1,3,10,12,6,15,5,11,8,0,7,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step436659 : Forces 13 101 16 [1,3,10,12,6,0,5,11,8,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step414806 : Forces 13 101 15 [1,3,10,12,6,0,5,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step436657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370365 : Forces 13 101 14 [1,3,10,12,6,0,5,11,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step414806
  decide +kernel

theorem step291561 : Forces 13 101 13 [1,3,10,12,6,0,5,11,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step370365
  decide +kernel

theorem step436660 : Forces 13 101 16 [1,3,10,0,6,12,5,11,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436661 : Forces 13 101 16 [1,3,10,15,6,12,5,11,8,0,7,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step436662 : Forces 13 101 16 [1,3,10,0,6,12,5,11,8,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step414807 : Forces 13 101 15 [1,3,10,0,6,12,5,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step436660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step370366 : Forces 13 101 14 [1,3,10,0,6,12,5,11,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step414807
  decide +kernel

theorem step291562 : Forces 13 101 13 [1,3,10,0,6,12,5,11,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step370366
  decide +kernel

theorem step291563 : Forces 13 101 13 [1,3,10,0,6,0,5,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step201232 : Forces 13 101 12 [1,3,10,0,6,0,5,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step291560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291561⟩, True.intro⟩, step291562⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291564 : Forces 13 101 13 [1,3,10,0,6,0,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step291565 : Forces 13 101 13 [1,3,10,12,6,0,5,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step291566 : Forces 13 101 13 [1,3,10,0,6,12,5,0,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step291567 : Forces 13 101 13 [1,3,10,0,6,0,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201233 : Forces 13 101 12 [1,3,10,0,6,0,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step291564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291565⟩, True.intro⟩, step291566⟩, True.intro⟩, step291567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126957 : Forces 13 101 11 [1,3,10,0,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step201229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201230⟩, True.intro⟩, step201231⟩, True.intro⟩, step201232⟩, True.intro⟩, step201233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201234 : Forces 13 101 12 [1,3,0,10,6,0,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201235 : Forces 13 101 12 [1,3,11,10,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step201236 : Forces 13 101 12 [1,3,0,10,6,11,5,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step201237 : Forces 13 101 12 [1,3,0,10,6,0,5,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step291568 : Forces 13 101 13 [1,3,0,10,6,0,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291569 : Forces 13 101 13 [1,3,12,10,6,0,5,0,8,11,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step291570 : Forces 13 101 13 [1,3,0,10,6,12,5,0,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step291571 : Forces 13 101 13 [1,3,0,10,6,0,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201238 : Forces 13 101 12 [1,3,0,10,6,0,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step291568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291569⟩, True.intro⟩, True.intro⟩, step291570⟩, True.intro⟩, step291571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126958 : Forces 13 101 11 [1,3,0,10,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step201234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201235⟩, True.intro⟩, True.intro⟩, step201236⟩, True.intro⟩, step201237⟩, True.intro⟩, step201238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201239 : Forces 13 101 12 [1,3,0,0,6,10,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step201240 : Forces 13 101 12 [1,3,11,0,6,10,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step291572 : Forces 13 101 13 [1,3,0,11,6,10,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step291573 : Forces 13 101 13 [1,3,12,11,6,10,5,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step291574 : Forces 13 101 13 [1,3,0,11,6,10,5,12,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step291575 : Forces 13 101 13 [1,3,0,11,6,10,5,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step201241 : Forces 13 101 12 [1,3,0,11,6,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step291572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291574⟩, True.intro⟩, step291575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201242 : Forces 13 101 12 [1,3,0,0,6,10,5,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step291576 : Forces 13 101 13 [1,3,0,0,6,10,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step291577 : Forces 13 101 13 [1,3,12,0,6,10,5,0,8,11,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step291578 : Forces 13 101 13 [1,3,0,12,6,10,5,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step291579 : Forces 13 101 13 [1,3,0,0,6,10,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step201243 : Forces 13 101 12 [1,3,0,0,6,10,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step291576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291577⟩, step291578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126959 : Forces 13 101 11 [1,3,0,0,6,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step201239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201240⟩, step201241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201242⟩, True.intro⟩, step201243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201244 : Forces 13 101 12 [1,3,0,0,6,0,5,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step201245 : Forces 13 101 12 [1,3,11,0,6,0,5,10,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step291580 : Forces 13 101 13 [1,3,0,11,6,0,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step291581 : Forces 13 101 13 [1,3,12,11,6,0,5,10,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step291582 : Forces 13 101 13 [1,3,0,11,6,12,5,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step291583 : Forces 13 101 13 [1,3,0,11,6,0,5,10,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step201246 : Forces 13 101 12 [1,3,0,11,6,0,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step291580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291581⟩, True.intro⟩, True.intro⟩, step291582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step291584 : Forces 13 101 13 [1,3,0,0,6,11,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step291585 : Forces 13 101 13 [1,3,12,0,6,11,5,10,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step291586 : Forces 13 101 13 [1,3,0,12,6,11,5,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step291587 : Forces 13 101 13 [1,3,0,0,6,11,5,10,8,12,7,2] [] Required := by
  refine priced 9999 [(833,p 0xf2c518828c2),(834,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step201247 : Forces 13 101 12 [1,3,0,0,6,11,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step291584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291585⟩, step291586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step291587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201248 : Forces 13 101 12 [1,3,0,0,6,0,5,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step126960 : Forces 13 101 11 [1,3,0,0,6,0,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step201244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201245⟩, step201246⟩, True.intro⟩, step201247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step201248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201249 : Forces 13 101 12 [1,3,0,0,6,0,5,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step291588 : Forces 13 101 13 [1,3,11,0,6,0,5,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step291589 : Forces 13 101 13 [1,3,11,12,6,0,5,0,8,10,7,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step291590 : Forces 13 101 13 [1,3,11,0,6,12,5,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step291591 : Forces 13 101 13 [1,3,11,0,6,0,5,12,8,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step201250 : Forces 13 101 12 [1,3,11,0,6,0,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step291588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291589⟩, True.intro⟩, step291590⟩, True.intro⟩, step291591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201251 : Forces 13 101 12 [1,3,0,11,6,0,5,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step201252 : Forces 13 101 12 [1,3,0,0,6,11,5,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step201253 : Forces 13 101 12 [1,3,0,0,6,0,5,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step126961 : Forces 13 101 11 [1,3,0,0,6,0,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step201249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201250⟩, step201251⟩, True.intro⟩, step201252⟩, True.intro⟩, step201253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69703 : Forces 13 101 10 [1,3,0,0,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step126956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126957⟩, step126958⟩, True.intro⟩, step126959⟩, True.intro⟩, step126960⟩, True.intro⟩, step126961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32586 : Forces 13 101 9 [1,3,0,0,6,0,5,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step69703
  decide +kernel

theorem step126962 : Forces 13 101 11 [1,3,0,0,6,0,5,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201254 : Forces 13 101 12 [1,3,10,0,6,0,5,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step201255 : Forces 13 101 12 [1,3,10,11,6,0,5,0,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step201256 : Forces 13 101 12 [1,3,10,0,6,11,5,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step201257 : Forces 13 101 12 [1,3,10,0,6,0,5,11,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step291592 : Forces 13 101 13 [1,3,10,0,6,0,5,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step291593 : Forces 13 101 13 [1,3,10,12,6,0,5,0,11,8,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step291594 : Forces 13 101 13 [1,3,10,0,6,12,5,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step291595 : Forces 13 101 13 [1,3,10,0,6,0,5,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201258 : Forces 13 101 12 [1,3,10,0,6,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step291592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step291593⟩, True.intro⟩, step291594⟩, True.intro⟩, step291595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126963 : Forces 13 101 11 [1,3,10,0,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step201254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step201255⟩, True.intro⟩, step201256⟩, True.intro⟩, step201257⟩, step201258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step201259 : Forces 13 101 12 [1,3,0,10,6,0,5,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step201260 : Forces 13 101 12 [1,3,11,10,6,0,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step201261 : Forces 13 101 12 [1,3,0,10,6,11,5,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step201262 : Forces 13 101 12 [1,3,0,10,6,0,5,11,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step291596 : Forces 13 101 13 [1,3,0,10,6,0,5,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step291597 : Forces 13 101 13 [1,3,12,10,6,0,5,0,11,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step291598 : Forces 13 101 13 [1,3,0,10,6,12,5,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step291599 : Forces 13 101 13 [1,3,0,10,6,0,5,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step201263 : Forces 13 101 12 [1,3,0,10,6,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step291596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291597⟩, True.intro⟩, True.intro⟩, step291598⟩, True.intro⟩, step291599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126964 : Forces 13 101 11 [1,3,0,10,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step201259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201260⟩, True.intro⟩, True.intro⟩, step201261⟩, True.intro⟩, step201262⟩, step201263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126965 : Forces 13 101 11 [1,3,0,0,6,10,5,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step126966 : Forces 13 101 11 [1,3,0,0,6,0,5,10,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step201264 : Forces 13 101 12 [1,3,0,0,6,0,5,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step201265 : Forces 13 101 12 [1,3,11,0,6,0,5,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step201266 : Forces 13 101 12 [1,3,0,11,6,0,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step201267 : Forces 13 101 12 [1,3,0,0,6,11,5,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step291600 : Forces 13 101 13 [1,3,0,0,6,0,5,11,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step291601 : Forces 13 101 13 [1,3,12,0,6,0,5,11,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step291602 : Forces 13 101 13 [1,3,0,12,6,0,5,11,10,8,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step291603 : Forces 13 101 13 [1,3,0,0,6,12,5,11,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step201268 : Forces 13 101 12 [1,3,0,0,6,0,5,11,10,8,7,2] [] Required := by
  refine splitGap ?_ step291600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step291601⟩, step291602⟩, True.intro⟩, step291603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126967 : Forces 13 101 11 [1,3,0,0,6,0,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step201264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step201265⟩, step201266⟩, True.intro⟩, step201267⟩, True.intro⟩, step201268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69704 : Forces 13 101 10 [1,3,0,0,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step126962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126963⟩, step126964⟩, True.intro⟩, step126965⟩, True.intro⟩, step126966⟩, step126967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32587 : Forces 13 101 9 [1,3,0,0,6,0,5,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step69704
  decide +kernel

theorem step14531 : Forces 13 101 8 [1,3,0,0,0,6,5,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step14532 : Forces 13 101 8 [1,3,7,0,0,6,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

end Pure13L101
