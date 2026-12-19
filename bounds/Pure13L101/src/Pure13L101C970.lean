import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33445 : Forces 13 101 9 [1,3,0,0,6,0,0,0,7,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33446 : Forces 13 101 9 [1,3,8,0,6,0,0,0,7,5,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step71900 : Forces 13 101 10 [1,3,0,8,6,0,0,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step71901 : Forces 13 101 10 [1,3,9,8,6,0,0,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130401 : Forces 13 101 11 [1,3,0,8,6,9,0,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130402 : Forces 13 101 11 [1,3,10,8,6,9,0,0,7,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step205436 : Forces 13 101 12 [1,3,0,8,6,9,10,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205437 : Forces 13 101 12 [1,3,11,8,6,9,10,0,7,5,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step205438 : Forces 13 101 12 [1,3,0,8,6,9,10,11,7,5,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step205439 : Forces 13 101 12 [1,3,0,8,6,9,10,0,7,5,11,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step130403 : Forces 13 101 11 [1,3,0,8,6,9,10,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205438⟩, True.intro⟩, True.intro⟩, step205439⟩, True.intro⟩
  decide +kernel

theorem step130404 : Forces 13 101 11 [1,3,0,8,6,9,0,10,7,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step130405 : Forces 13 101 11 [1,3,0,8,6,9,0,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71902 : Forces 13 101 10 [1,3,0,8,6,9,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130403⟩, step130404⟩, True.intro⟩, True.intro⟩, step130405⟩, True.intro⟩
  decide +kernel

theorem step130406 : Forces 13 101 11 [1,3,0,8,6,0,9,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130407 : Forces 13 101 11 [1,3,10,8,6,0,9,0,7,5,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step205440 : Forces 13 101 12 [1,3,0,8,6,10,9,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205441 : Forces 13 101 12 [1,3,11,8,6,10,9,0,7,5,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step205442 : Forces 13 101 12 [1,3,0,8,6,10,9,11,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step205443 : Forces 13 101 12 [1,3,0,8,6,10,9,0,7,5,11,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step130408 : Forces 13 101 11 [1,3,0,8,6,10,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205442⟩, True.intro⟩, True.intro⟩, step205443⟩, True.intro⟩
  decide +kernel

theorem step130409 : Forces 13 101 11 [1,3,0,8,6,0,9,10,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130410 : Forces 13 101 11 [1,3,0,8,6,0,9,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71903 : Forces 13 101 10 [1,3,0,8,6,0,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130407⟩, True.intro⟩, True.intro⟩, step130408⟩, True.intro⟩, step130409⟩, True.intro⟩, True.intro⟩, step130410⟩, True.intro⟩
  decide +kernel

theorem step71904 : Forces 13 101 10 [1,3,0,8,6,0,0,9,7,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41544831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step71905 : Forces 13 101 10 [1,3,0,8,6,0,0,0,7,5,9,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step33447 : Forces 13 101 9 [1,3,0,8,6,0,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step71900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71901⟩, True.intro⟩, True.intro⟩, step71902⟩, step71903⟩, step71904⟩, True.intro⟩, True.intro⟩, step71905⟩, True.intro⟩
  decide +kernel

theorem step71906 : Forces 13 101 10 [1,3,0,0,6,8,0,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step71907 : Forces 13 101 10 [1,3,9,0,6,8,0,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130411 : Forces 13 101 11 [1,3,0,9,6,8,0,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step130412 : Forces 13 101 11 [1,3,10,9,6,8,0,0,7,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step205444 : Forces 13 101 12 [1,3,0,9,6,8,10,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205445 : Forces 13 101 12 [1,3,11,9,6,8,10,0,7,5,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step205446 : Forces 13 101 12 [1,3,0,9,6,8,10,11,7,5,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step205447 : Forces 13 101 12 [1,3,0,9,6,8,10,0,7,5,11,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step130413 : Forces 13 101 11 [1,3,0,9,6,8,10,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205446⟩, True.intro⟩, True.intro⟩, step205447⟩, True.intro⟩
  decide +kernel

theorem step130414 : Forces 13 101 11 [1,3,0,9,6,8,0,10,7,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step130415 : Forces 13 101 11 [1,3,0,9,6,8,0,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71908 : Forces 13 101 10 [1,3,0,9,6,8,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130413⟩, step130414⟩, True.intro⟩, True.intro⟩, step130415⟩, True.intro⟩
  decide +kernel

theorem step130416 : Forces 13 101 11 [1,3,0,0,6,8,9,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step130417 : Forces 13 101 11 [1,3,10,0,6,8,9,0,7,5,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step205448 : Forces 13 101 12 [1,3,0,10,6,8,9,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205449 : Forces 13 101 12 [1,3,11,10,6,8,9,0,7,5,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step205450 : Forces 13 101 12 [1,3,0,10,6,8,9,11,7,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205451 : Forces 13 101 12 [1,3,0,10,6,8,9,0,7,5,11,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step130418 : Forces 13 101 11 [1,3,0,10,6,8,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205450⟩, True.intro⟩, True.intro⟩, step205451⟩, True.intro⟩
  decide +kernel

theorem step130419 : Forces 13 101 11 [1,3,0,0,6,8,9,10,7,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step130420 : Forces 13 101 11 [1,3,0,0,6,8,9,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71909 : Forces 13 101 10 [1,3,0,0,6,8,9,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130417⟩, step130418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130419⟩, True.intro⟩, True.intro⟩, step130420⟩, True.intro⟩
  decide +kernel

theorem step71910 : Forces 13 101 10 [1,3,0,0,6,8,0,9,7,5,0,2] [] Required := by
  refine priced 9999 [(1000,p 0x3262d4316918b41524e610728d2c518828c2),(222,p 0x19316a18b4911ce60e728d1c318818c2),(111,p 0x3262d431690e738d1c318818c2)] ?_
  decide +kernel

theorem step71911 : Forces 13 101 10 [1,3,0,0,6,8,0,0,7,5,9,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step33448 : Forces 13 101 9 [1,3,0,0,6,8,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step71906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71907⟩, step71908⟩, True.intro⟩, True.intro⟩, step71909⟩, step71910⟩, True.intro⟩, True.intro⟩, step71911⟩, True.intro⟩
  decide +kernel

theorem step71912 : Forces 13 101 10 [1,3,0,0,6,0,8,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71913 : Forces 13 101 10 [1,3,9,0,6,0,8,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130421 : Forces 13 101 11 [1,3,0,9,6,0,8,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130422 : Forces 13 101 11 [1,3,10,9,6,0,8,0,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step205452 : Forces 13 101 12 [1,3,0,9,6,10,8,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205453 : Forces 13 101 12 [1,3,11,9,6,10,8,0,7,5,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step205454 : Forces 13 101 12 [1,3,0,9,6,10,8,11,7,5,0,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step205455 : Forces 13 101 12 [1,3,0,9,6,10,8,0,7,5,11,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step130423 : Forces 13 101 11 [1,3,0,9,6,10,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205454⟩, True.intro⟩, True.intro⟩, step205455⟩, True.intro⟩
  decide +kernel

theorem step130424 : Forces 13 101 11 [1,3,0,9,6,0,8,10,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130425 : Forces 13 101 11 [1,3,0,9,6,0,8,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71914 : Forces 13 101 10 [1,3,0,9,6,0,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130422⟩, True.intro⟩, True.intro⟩, step130423⟩, True.intro⟩, step130424⟩, True.intro⟩, True.intro⟩, step130425⟩, True.intro⟩
  decide +kernel

theorem step130426 : Forces 13 101 11 [1,3,0,0,6,9,8,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step205456 : Forces 13 101 12 [1,3,10,0,6,9,8,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step205457 : Forces 13 101 12 [1,3,10,11,6,9,8,0,7,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step205458 : Forces 13 101 12 [1,3,10,0,6,9,8,11,7,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205459 : Forces 13 101 12 [1,3,10,0,6,9,8,0,7,5,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130427 : Forces 13 101 11 [1,3,10,0,6,9,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205458⟩, True.intro⟩, True.intro⟩, step205459⟩, True.intro⟩
  decide +kernel

theorem step205460 : Forces 13 101 12 [1,3,0,10,6,9,8,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205461 : Forces 13 101 12 [1,3,11,10,6,9,8,0,7,5,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step205462 : Forces 13 101 12 [1,3,0,10,6,9,8,11,7,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205463 : Forces 13 101 12 [1,3,0,10,6,9,8,0,7,5,11,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step130428 : Forces 13 101 11 [1,3,0,10,6,9,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205462⟩, True.intro⟩, True.intro⟩, step205463⟩, True.intro⟩
  decide +kernel

theorem step130429 : Forces 13 101 11 [1,3,0,0,6,9,8,10,7,5,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step130430 : Forces 13 101 11 [1,3,0,0,6,9,8,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71915 : Forces 13 101 10 [1,3,0,0,6,9,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130427⟩, step130428⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130429⟩, True.intro⟩, True.intro⟩, step130430⟩, True.intro⟩
  decide +kernel

theorem step71916 : Forces 13 101 10 [1,3,0,0,6,0,8,9,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step130431 : Forces 13 101 11 [1,3,0,0,6,0,8,0,7,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step130432 : Forces 13 101 11 [1,3,10,0,6,0,8,0,7,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step130433 : Forces 13 101 11 [1,3,0,10,6,0,8,0,7,5,9,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step130434 : Forces 13 101 11 [1,3,0,0,6,10,8,0,7,5,9,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step130435 : Forces 13 101 11 [1,3,0,0,6,0,8,10,7,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step71917 : Forces 13 101 10 [1,3,0,0,6,0,8,0,7,5,9,2] [] Required := by
  refine splitGap ?_ step130431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130432⟩, step130433⟩, True.intro⟩, step130434⟩, True.intro⟩, step130435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33449 : Forces 13 101 9 [1,3,0,0,6,0,8,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step71912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71913⟩, step71914⟩, True.intro⟩, step71915⟩, True.intro⟩, step71916⟩, True.intro⟩, True.intro⟩, step71917⟩, True.intro⟩
  decide +kernel

theorem step33450 : Forces 13 101 9 [1,3,0,0,6,0,0,8,7,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step33451 : Forces 13 101 9 [1,3,0,0,6,0,0,0,7,5,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x9a278c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step14721 : Forces 13 101 8 [1,3,0,0,6,0,0,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step33445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33446⟩, step33447⟩, True.intro⟩, step33448⟩, step33449⟩, step33450⟩, True.intro⟩, True.intro⟩, step33451⟩, True.intro⟩
  decide +kernel

theorem step33452 : Forces 13 101 9 [1,3,0,0,6,0,0,0,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33453 : Forces 13 101 9 [1,3,8,0,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step33454 : Forces 13 101 9 [1,3,0,8,6,0,0,0,0,5,7,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step33455 : Forces 13 101 9 [1,3,0,0,6,8,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step130436 : Forces 13 101 11 [1,3,0,0,6,0,8,0,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step130437 : Forces 13 101 11 [1,3,10,0,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205464 : Forces 13 101 12 [1,3,0,10,6,0,8,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step205465 : Forces 13 101 12 [1,3,11,10,6,0,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373720 : Forces 13 101 14 [1,3,0,10,6,11,8,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373721 : Forces 13 101 14 [1,3,13,10,6,11,8,0,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step437342 : Forces 13 101 16 [1,3,0,10,6,11,8,13,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437343 : Forces 13 101 16 [1,3,15,10,6,11,8,13,0,5,7,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step437344 : Forces 13 101 16 [1,3,0,10,6,11,8,13,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step416422 : Forces 13 101 15 [1,3,0,10,6,11,8,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step437342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373722 : Forces 13 101 14 [1,3,0,10,6,11,8,13,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416422
  decide +kernel

theorem step373723 : Forces 13 101 14 [1,3,0,10,6,11,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296490 : Forces 13 101 13 [1,3,0,10,6,11,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373722⟩, step373723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205466 : Forces 13 101 12 [1,3,0,10,6,11,8,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296490
  decide +kernel

theorem step373724 : Forces 13 101 14 [1,3,0,10,6,0,8,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373725 : Forces 13 101 14 [1,3,13,10,6,0,8,11,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step373726 : Forces 13 101 14 [1,3,0,10,6,13,8,11,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step437345 : Forces 13 101 16 [1,3,0,10,6,0,8,11,13,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437346 : Forces 13 101 16 [1,3,15,10,6,0,8,11,13,5,7,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step437347 : Forces 13 101 16 [1,3,0,10,6,15,8,11,13,5,7,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step416423 : Forces 13 101 15 [1,3,0,10,6,0,8,11,13,5,7,2] [] Required := by
  refine splitGap ?_ step437345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437346⟩, True.intro⟩, True.intro⟩, step437347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373727 : Forces 13 101 14 [1,3,0,10,6,0,8,11,13,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416423
  decide +kernel

theorem step296491 : Forces 13 101 13 [1,3,0,10,6,0,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373725⟩, True.intro⟩, True.intro⟩, step373726⟩, True.intro⟩, True.intro⟩, step373727⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205467 : Forces 13 101 12 [1,3,0,10,6,0,8,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296491
  decide +kernel

theorem step205468 : Forces 13 101 12 [1,3,0,10,6,0,8,0,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130438 : Forces 13 101 11 [1,3,0,10,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205465⟩, True.intro⟩, True.intro⟩, step205466⟩, True.intro⟩, step205467⟩, step205468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205469 : Forces 13 101 12 [1,3,0,0,6,10,8,0,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step205470 : Forces 13 101 12 [1,3,11,0,6,10,8,0,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373728 : Forces 13 101 14 [1,3,0,11,6,10,8,0,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step373729 : Forces 13 101 14 [1,3,13,11,6,10,8,0,0,5,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step437348 : Forces 13 101 16 [1,3,0,11,6,10,8,13,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437349 : Forces 13 101 16 [1,3,15,11,6,10,8,13,0,5,7,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step437350 : Forces 13 101 16 [1,3,0,11,6,10,8,13,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step416424 : Forces 13 101 15 [1,3,0,11,6,10,8,13,0,5,7,2] [] Required := by
  refine splitGap ?_ step437348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373730 : Forces 13 101 14 [1,3,0,11,6,10,8,13,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416424
  decide +kernel

theorem step373731 : Forces 13 101 14 [1,3,0,11,6,10,8,0,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296492 : Forces 13 101 13 [1,3,0,11,6,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step373728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373730⟩, step373731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205471 : Forces 13 101 12 [1,3,0,11,6,10,8,0,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296492
  decide +kernel

theorem step373732 : Forces 13 101 14 [1,3,0,0,6,10,8,11,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step373733 : Forces 13 101 14 [1,3,13,0,6,10,8,11,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step373734 : Forces 13 101 14 [1,3,0,13,6,10,8,11,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step373735 : Forces 13 101 14 [1,3,0,0,6,10,8,11,13,5,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step296493 : Forces 13 101 13 [1,3,0,0,6,10,8,11,0,5,7,2] [] Required := by
  refine splitGap ?_ step373732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373733⟩, step373734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205472 : Forces 13 101 12 [1,3,0,0,6,10,8,11,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296493
  decide +kernel

theorem step205473 : Forces 13 101 12 [1,3,0,0,6,10,8,0,11,5,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step130439 : Forces 13 101 11 [1,3,0,0,6,10,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step205469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205470⟩, step205471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205472⟩, step205473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205474 : Forces 13 101 12 [1,3,0,0,6,0,8,10,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step205475 : Forces 13 101 12 [1,3,11,0,6,0,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373736 : Forces 13 101 14 [1,3,0,11,6,0,8,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373737 : Forces 13 101 14 [1,3,13,11,6,0,8,10,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step437351 : Forces 13 101 16 [1,3,0,11,6,13,8,10,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437352 : Forces 13 101 16 [1,3,15,11,6,13,8,10,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step437353 : Forces 13 101 16 [1,3,0,11,6,13,8,10,15,5,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step416425 : Forces 13 101 15 [1,3,0,11,6,13,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step437351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373738 : Forces 13 101 14 [1,3,0,11,6,13,8,10,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416425
  decide +kernel

theorem step373739 : Forces 13 101 14 [1,3,0,11,6,0,8,10,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296494 : Forces 13 101 13 [1,3,0,11,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373737⟩, True.intro⟩, True.intro⟩, step373738⟩, True.intro⟩, True.intro⟩, step373739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205476 : Forces 13 101 12 [1,3,0,11,6,0,8,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296494
  decide +kernel

theorem step373740 : Forces 13 101 14 [1,3,0,0,6,11,8,10,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step373741 : Forces 13 101 14 [1,3,13,0,6,11,8,10,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step373742 : Forces 13 101 14 [1,3,0,13,6,11,8,10,0,5,7,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step373743 : Forces 13 101 14 [1,3,0,0,6,11,8,10,13,5,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step296495 : Forces 13 101 13 [1,3,0,0,6,11,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step373740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373741⟩, step373742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205477 : Forces 13 101 12 [1,3,0,0,6,11,8,10,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296495
  decide +kernel

theorem step205478 : Forces 13 101 12 [1,3,0,0,6,0,8,10,11,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step130440 : Forces 13 101 11 [1,3,0,0,6,0,8,10,0,5,7,2] [] Required := by
  refine splitGap ?_ step205474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205475⟩, step205476⟩, True.intro⟩, step205477⟩, True.intro⟩, True.intro⟩, step205478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130441 : Forces 13 101 11 [1,3,0,0,6,0,8,0,10,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71918 : Forces 13 101 10 [1,3,0,0,6,0,8,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step130436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130437⟩, step130438⟩, True.intro⟩, step130439⟩, True.intro⟩, step130440⟩, step130441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33456 : Forces 13 101 9 [1,3,0,0,6,0,8,0,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step71918
  decide +kernel

theorem step130442 : Forces 13 101 11 [1,3,0,0,6,0,0,8,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step130443 : Forces 13 101 11 [1,3,10,0,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step205479 : Forces 13 101 12 [1,3,0,10,6,0,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step205480 : Forces 13 101 12 [1,3,11,10,6,0,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373744 : Forces 13 101 14 [1,3,0,10,6,11,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373745 : Forces 13 101 14 [1,3,13,10,6,11,0,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step437354 : Forces 13 101 16 [1,3,0,10,6,11,13,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437355 : Forces 13 101 16 [1,3,15,10,6,11,13,8,0,5,7,2] [] Required := by
  refine priced 2 [(2,p 0x4a52)] ?_
  decide +kernel

theorem step437356 : Forces 13 101 16 [1,3,0,10,6,11,13,8,15,5,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step416426 : Forces 13 101 15 [1,3,0,10,6,11,13,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step437354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373746 : Forces 13 101 14 [1,3,0,10,6,11,13,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416426
  decide +kernel

theorem step373747 : Forces 13 101 14 [1,3,0,10,6,11,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296496 : Forces 13 101 13 [1,3,0,10,6,11,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373746⟩, True.intro⟩, step373747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205481 : Forces 13 101 12 [1,3,0,10,6,11,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296496
  decide +kernel

theorem step373748 : Forces 13 101 14 [1,3,0,10,6,0,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373749 : Forces 13 101 14 [1,3,13,10,6,0,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step373750 : Forces 13 101 14 [1,3,0,10,6,13,11,8,0,5,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step437357 : Forces 13 101 16 [1,3,0,10,6,0,11,8,13,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437358 : Forces 13 101 16 [1,3,15,10,6,0,11,8,13,5,7,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step437359 : Forces 13 101 16 [1,3,0,10,6,15,11,8,13,5,7,2] [] Required := by
  refine collision 5 7 7 10 26 ?_
  decide +kernel

theorem step416427 : Forces 13 101 15 [1,3,0,10,6,0,11,8,13,5,7,2] [] Required := by
  refine splitGap ?_ step437357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437358⟩, True.intro⟩, True.intro⟩, step437359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373751 : Forces 13 101 14 [1,3,0,10,6,0,11,8,13,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416427
  decide +kernel

theorem step296497 : Forces 13 101 13 [1,3,0,10,6,0,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373749⟩, True.intro⟩, True.intro⟩, step373750⟩, True.intro⟩, True.intro⟩, step373751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205482 : Forces 13 101 12 [1,3,0,10,6,0,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296497
  decide +kernel

theorem step205483 : Forces 13 101 12 [1,3,0,10,6,0,0,8,11,5,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130444 : Forces 13 101 11 [1,3,0,10,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205480⟩, True.intro⟩, True.intro⟩, step205481⟩, step205482⟩, True.intro⟩, step205483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205484 : Forces 13 101 12 [1,3,0,0,6,10,0,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step205485 : Forces 13 101 12 [1,3,11,0,6,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373752 : Forces 13 101 14 [1,3,0,11,6,10,0,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step373753 : Forces 13 101 14 [1,3,13,11,6,10,0,8,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step437360 : Forces 13 101 16 [1,3,0,11,6,10,13,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437361 : Forces 13 101 16 [1,3,15,11,6,10,13,8,0,5,7,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step437362 : Forces 13 101 16 [1,3,0,11,6,10,13,8,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step416428 : Forces 13 101 15 [1,3,0,11,6,10,13,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step437360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437361⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373754 : Forces 13 101 14 [1,3,0,11,6,10,13,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416428
  decide +kernel

theorem step373755 : Forces 13 101 14 [1,3,0,11,6,10,0,8,13,5,7,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step296498 : Forces 13 101 13 [1,3,0,11,6,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373754⟩, True.intro⟩, step373755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205486 : Forces 13 101 12 [1,3,0,11,6,10,0,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296498
  decide +kernel

theorem step373756 : Forces 13 101 14 [1,3,0,0,6,10,11,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step373757 : Forces 13 101 14 [1,3,13,0,6,10,11,8,0,5,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step373758 : Forces 13 101 14 [1,3,0,13,6,10,11,8,0,5,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step373759 : Forces 13 101 14 [1,3,0,0,6,10,11,8,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step296499 : Forces 13 101 13 [1,3,0,0,6,10,11,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373757⟩, step373758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205487 : Forces 13 101 12 [1,3,0,0,6,10,11,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296499
  decide +kernel

theorem step205488 : Forces 13 101 12 [1,3,0,0,6,10,0,8,11,5,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step130445 : Forces 13 101 11 [1,3,0,0,6,10,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205485⟩, step205486⟩, True.intro⟩, True.intro⟩, step205487⟩, True.intro⟩, step205488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205489 : Forces 13 101 12 [1,3,0,0,6,0,10,8,0,5,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step205490 : Forces 13 101 12 [1,3,11,0,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step373760 : Forces 13 101 14 [1,3,0,11,6,0,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step373761 : Forces 13 101 14 [1,3,13,11,6,0,10,8,0,5,7,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step437363 : Forces 13 101 16 [1,3,0,11,6,13,10,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437364 : Forces 13 101 16 [1,3,15,11,6,13,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step437365 : Forces 13 101 16 [1,3,0,11,6,13,10,8,15,5,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step416429 : Forces 13 101 15 [1,3,0,11,6,13,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step437363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373762 : Forces 13 101 14 [1,3,0,11,6,13,10,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416429
  decide +kernel

theorem step373763 : Forces 13 101 14 [1,3,0,11,6,0,10,8,13,5,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step296500 : Forces 13 101 13 [1,3,0,11,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373761⟩, True.intro⟩, True.intro⟩, step373762⟩, True.intro⟩, True.intro⟩, step373763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205491 : Forces 13 101 12 [1,3,0,11,6,0,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296500
  decide +kernel

theorem step373764 : Forces 13 101 14 [1,3,0,0,6,11,10,8,0,5,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step373765 : Forces 13 101 14 [1,3,13,0,6,11,10,8,0,5,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step437366 : Forces 13 101 16 [1,3,0,13,6,11,10,8,0,5,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437367 : Forces 13 101 16 [1,3,15,13,6,11,10,8,0,5,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step437368 : Forces 13 101 16 [1,3,0,13,6,11,10,8,15,5,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step416430 : Forces 13 101 15 [1,3,0,13,6,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step437366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373766 : Forces 13 101 14 [1,3,0,13,6,11,10,8,0,5,7,2] [] Required := by
  refine advance 9 12 ?_ step416430
  decide +kernel

theorem step373767 : Forces 13 101 14 [1,3,0,0,6,11,10,8,13,5,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step296501 : Forces 13 101 13 [1,3,0,0,6,11,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step373764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373765⟩, step373766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205492 : Forces 13 101 12 [1,3,0,0,6,11,10,8,0,5,7,2] [] Required := by
  refine advance 9 11 ?_ step296501
  decide +kernel

theorem step205493 : Forces 13 101 12 [1,3,0,0,6,0,10,8,11,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step130446 : Forces 13 101 11 [1,3,0,0,6,0,10,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step205489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205490⟩, step205491⟩, True.intro⟩, step205492⟩, True.intro⟩, True.intro⟩, step205493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130447 : Forces 13 101 11 [1,3,0,0,6,0,0,8,10,5,7,2] [] Required := by
  refine priced 3 [(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step71919 : Forces 13 101 10 [1,3,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine splitGap ?_ step130442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130443⟩, step130444⟩, True.intro⟩, step130445⟩, step130446⟩, True.intro⟩, step130447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33457 : Forces 13 101 9 [1,3,0,0,6,0,0,8,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step71919
  decide +kernel

theorem step33458 : Forces 13 101 9 [1,3,0,0,6,0,0,0,8,5,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x9a278c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step14722 : Forces 13 101 8 [1,3,0,0,6,0,0,0,0,5,7,2] [] Required := by
  refine splitGap ?_ step33452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33453⟩, step33454⟩, True.intro⟩, step33455⟩, step33456⟩, step33457⟩, step33458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14723 : Forces 13 101 8 [1,3,0,0,0,6,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
