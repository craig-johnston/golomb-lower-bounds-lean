import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33293 : Forces 13 101 9 [1,3,0,0,0,0,7,6,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x659314918a41344f2c518828c2),(1,p 0x32c98a4913cd24418820c2),(1,p 0xc98a50f34b1c318818c2)] ?_
  decide +kernel

theorem step33294 : Forces 13 101 9 [1,3,8,0,0,0,7,6,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step71525 : Forces 13 101 10 [1,3,0,8,0,0,7,6,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step71526 : Forces 13 101 10 [1,3,9,8,0,0,7,6,5,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step71527 : Forces 13 101 10 [1,3,0,8,9,0,7,6,5,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step71528 : Forces 13 101 10 [1,3,0,8,0,9,7,6,5,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71529 : Forces 13 101 10 [1,3,0,8,0,0,7,6,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step71530 : Forces 13 101 10 [1,3,0,8,0,0,7,6,5,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step33295 : Forces 13 101 9 [1,3,0,8,0,0,7,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step71525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71526⟩, True.intro⟩, step71527⟩, step71528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71529⟩, step71530⟩, True.intro⟩
  decide +kernel

theorem step33296 : Forces 13 101 9 [1,3,0,0,8,0,7,6,5,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step33297 : Forces 13 101 9 [1,3,0,0,0,8,7,6,5,0,0,2] [] Required := by
  refine priced 10000 [(230,p 0x659314918a40c51c528c4d334618830c2),(460,p 0x1964c524529044d24418820c2),(574,p 0x1964b52452903cd24418820c2),(345,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step33298 : Forces 13 101 9 [1,3,0,0,0,0,7,6,5,8,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step71531 : Forces 13 101 10 [1,3,0,0,0,0,7,6,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step71532 : Forces 13 101 10 [1,3,9,0,0,0,7,6,5,0,8,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step295505 : Forces 13 101 13 [1,3,0,9,0,0,7,6,5,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step295506 : Forces 13 101 13 [1,3,12,9,0,0,7,6,5,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step295507 : Forces 13 101 13 [1,3,0,9,12,0,7,6,5,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931439882c518828c2),(454,p 0xc98a48c520528e4c831431882c518828c2),(1818,p 0x631818c6)] ?_
  decide +kernel

theorem step416078 : Forces 13 101 15 [1,3,0,9,0,12,7,6,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step416079 : Forces 13 101 15 [1,3,14,9,0,12,7,6,5,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step437121 : Forces 13 101 16 [1,3,0,9,14,12,7,6,5,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437122 : Forces 13 101 16 [1,3,15,9,14,12,7,6,5,0,8,2] [] Required := by
  refine collision 1 3 6 9 18 ?_
  decide +kernel

theorem step437123 : Forces 13 101 16 [1,3,0,9,14,12,7,6,5,15,8,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step416080 : Forces 13 101 15 [1,3,0,9,14,12,7,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step437121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416081 : Forces 13 101 15 [1,3,0,9,0,12,7,6,5,14,8,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step373020 : Forces 13 101 14 [1,3,0,9,0,12,7,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step416078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416079⟩, True.intro⟩, step416080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295508 : Forces 13 101 13 [1,3,0,9,0,12,7,6,5,0,8,2] [] Required := by
  refine advance 6 8 ?_ step373020
  decide +kernel

theorem step295509 : Forces 13 101 13 [1,3,0,9,0,0,7,6,5,12,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step204578 : Forces 13 101 12 [1,3,0,9,0,0,7,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step295505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295506⟩, True.intro⟩, step295507⟩, step295508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129668 : Forces 13 101 11 [1,3,0,9,0,0,7,6,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step204578
  decide +kernel

theorem step71533 : Forces 13 101 10 [1,3,0,9,0,0,7,6,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129668
  decide +kernel

theorem step71534 : Forces 13 101 10 [1,3,0,0,9,0,7,6,5,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x19314918a40a51c992628f2c518828c2),(333,p 0x19314918a40a51c992628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step71535 : Forces 13 101 10 [1,3,0,0,0,9,7,6,5,0,8,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e44d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step71536 : Forces 13 101 10 [1,3,0,0,0,0,7,6,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step33299 : Forces 13 101 9 [1,3,0,0,0,0,7,6,5,0,8,2] [] Required := by
  refine splitGap ?_ step71531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71532⟩, step71533⟩, step71534⟩, step71535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14680 : Forces 13 101 8 [1,3,0,0,0,0,7,6,5,0,0,2] [] Required := by
  refine splitGap ?_ step33293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33294⟩, step33295⟩, step33296⟩, step33297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33298⟩, step33299⟩, True.intro⟩
  decide +kernel

theorem step14681 : Forces 13 101 8 [1,3,0,0,0,0,0,6,5,7,0,2] [] Required := by
  refine priced 40 [(3,p 0xc98b50c5a462d055344d34518828c2),(1,p 0xc98b50c5a462d05533cd24418820c2),(1,p 0xc98b50c5a462d04d134d24318818c2)] ?_
  decide +kernel

end Pure13L101
