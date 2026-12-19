import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30651 : Forces 14 118 11 [1,3,0,0,9,0,7,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56796 : Forces 14 118 12 [1,3,10,0,9,0,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step56797 : Forces 14 118 12 [1,3,10,11,9,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step97480 : Forces 14 118 13 [1,3,10,0,9,11,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97481 : Forces 14 118 13 [1,3,10,12,9,11,7,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step175218 : Forces 14 118 16 [1,3,10,0,9,11,7,12,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175219 : Forces 14 118 16 [1,3,10,15,9,11,7,12,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step175220 : Forces 14 118 16 [1,3,10,0,9,11,7,12,15,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step175221 : Forces 14 118 16 [1,3,10,0,9,11,7,12,0,5,15,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step164457 : Forces 14 118 15 [1,3,10,0,9,11,7,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175220⟩, True.intro⟩, step175221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138720 : Forces 14 118 14 [1,3,10,0,9,11,7,12,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164457
  decide +kernel

theorem step97482 : Forces 14 118 13 [1,3,10,0,9,11,7,12,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138720
  decide +kernel

theorem step175222 : Forces 14 118 16 [1,3,10,0,9,11,7,0,12,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step175223 : Forces 14 118 16 [1,3,10,15,9,11,7,0,12,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step175224 : Forces 14 118 16 [1,3,10,0,9,11,7,15,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step175225 : Forces 14 118 16 [1,3,10,0,9,11,7,0,12,5,15,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step164458 : Forces 14 118 15 [1,3,10,0,9,11,7,0,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step175222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175224⟩, True.intro⟩, True.intro⟩, step175225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138721 : Forces 14 118 14 [1,3,10,0,9,11,7,0,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164458
  decide +kernel

theorem step97483 : Forces 14 118 13 [1,3,10,0,9,11,7,0,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138721
  decide +kernel

theorem step97484 : Forces 14 118 13 [1,3,10,0,9,11,7,0,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56798 : Forces 14 118 12 [1,3,10,0,9,11,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97482⟩, step97483⟩, True.intro⟩, step97484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97485 : Forces 14 118 13 [1,3,10,0,9,0,7,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97486 : Forces 14 118 13 [1,3,10,12,9,0,7,11,0,5,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step175226 : Forces 14 118 16 [1,3,10,0,9,12,7,11,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175227 : Forces 14 118 16 [1,3,10,15,9,12,7,11,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step181733 : Forces 14 118 17 [1,3,10,0,9,12,7,11,15,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181734 : Forces 14 118 17 [1,3,10,16,9,12,7,11,15,5,0,6,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step181735 : Forces 14 118 17 [1,3,10,0,9,12,7,11,15,5,16,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step175228 : Forces 14 118 16 [1,3,10,0,9,12,7,11,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step181733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175229 : Forces 14 118 16 [1,3,10,0,9,12,7,11,0,5,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step164459 : Forces 14 118 15 [1,3,10,0,9,12,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175228⟩, True.intro⟩, step175229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138722 : Forces 14 118 14 [1,3,10,0,9,12,7,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164459
  decide +kernel

theorem step97487 : Forces 14 118 13 [1,3,10,0,9,12,7,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138722
  decide +kernel

theorem step97488 : Forces 14 118 13 [1,3,10,0,9,0,7,11,12,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831468a41852082902),(555,p 0x6cd5a862d244831468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step97489 : Forces 14 118 13 [1,3,10,0,9,0,7,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56799 : Forces 14 118 12 [1,3,10,0,9,0,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97486⟩, True.intro⟩, step97487⟩, True.intro⟩, True.intro⟩, step97488⟩, True.intro⟩, step97489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97490 : Forces 14 118 13 [1,3,10,0,9,0,7,0,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step97491 : Forces 14 118 13 [1,3,10,12,9,0,7,0,11,5,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x6cd5a86ad254a41c99062873103186),(588,p 0x366ad431692a520e4473143188),(589,p 0x8420318c)] ?_
  decide +kernel

theorem step175230 : Forces 14 118 16 [1,3,10,0,9,12,7,0,11,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step175231 : Forces 14 118 16 [1,3,10,15,9,12,7,0,11,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step185291 : Forces 14 118 18 [1,3,10,0,9,12,7,15,11,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185292 : Forces 14 118 18 [1,3,10,17,9,12,7,15,11,5,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step185293 : Forces 14 118 18 [1,3,10,0,9,12,7,15,11,5,17,6,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step181736 : Forces 14 118 17 [1,3,10,0,9,12,7,15,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step185291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175232 : Forces 14 118 16 [1,3,10,0,9,12,7,15,11,5,0,6,2] [] Required := by
  refine advance 8 10 ?_ step181736
  decide +kernel

theorem step175233 : Forces 14 118 16 [1,3,10,0,9,12,7,0,11,5,15,6,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step164460 : Forces 14 118 15 [1,3,10,0,9,12,7,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step175230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175232⟩, True.intro⟩, True.intro⟩, step175233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138723 : Forces 14 118 14 [1,3,10,0,9,12,7,0,11,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164460
  decide +kernel

theorem step97492 : Forces 14 118 13 [1,3,10,0,9,12,7,0,11,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138723
  decide +kernel

theorem step97493 : Forces 14 118 13 [1,3,10,0,9,0,7,12,11,5,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xd9ab50d5a45ad04c831468a41852082902),(555,p 0x6cd5a862d244831468a41852082902),(1667,p 0x318c)] ?_
  decide +kernel

theorem step97494 : Forces 14 118 13 [1,3,10,0,9,0,7,0,11,5,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step56800 : Forces 14 118 12 [1,3,10,0,9,0,7,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97491⟩, True.intro⟩, step97492⟩, True.intro⟩, step97493⟩, True.intro⟩, True.intro⟩, step97494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56801 : Forces 14 118 12 [1,3,10,0,9,0,7,0,0,5,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0xdae520e44831458a41852082902),(1429,p 0x2a890838f1cc5162106)] ?_
  decide +kernel

theorem step30652 : Forces 14 118 11 [1,3,10,0,9,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56797⟩, True.intro⟩, step56798⟩, True.intro⟩, step56799⟩, step56800⟩, True.intro⟩, step56801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30653 : Forces 14 118 11 [1,3,0,10,9,0,7,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a8daa520e4c831441882c518828c2),(371,p 0x6cd5a8daa520e44831439882c518828c2),(370,p 0x6cd5a8caa520e44831439882c518828c2),(370,p 0x16b588420318c)] ?_
  decide +kernel

theorem step56802 : Forces 14 118 12 [1,3,0,0,9,10,7,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step97495 : Forces 14 118 13 [1,3,11,0,9,10,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97496 : Forces 14 118 13 [1,3,11,12,9,10,7,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step97497 : Forces 14 118 13 [1,3,11,0,9,10,7,12,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97498 : Forces 14 118 13 [1,3,11,0,9,10,7,0,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97499 : Forces 14 118 13 [1,3,11,0,9,10,7,0,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56803 : Forces 14 118 12 [1,3,11,0,9,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97497⟩, step97498⟩, True.intro⟩, step97499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97500 : Forces 14 118 13 [1,3,0,11,9,10,7,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97501 : Forces 14 118 13 [1,3,12,11,9,10,7,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step97502 : Forces 14 118 13 [1,3,0,11,9,10,7,12,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97503 : Forces 14 118 13 [1,3,0,11,9,10,7,0,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97504 : Forces 14 118 13 [1,3,0,11,9,10,7,0,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56804 : Forces 14 118 12 [1,3,0,11,9,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97502⟩, step97503⟩, True.intro⟩, step97504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97505 : Forces 14 118 13 [1,3,0,0,9,10,7,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138724 : Forces 14 118 14 [1,3,12,0,9,10,7,11,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138725 : Forces 14 118 14 [1,3,12,13,9,10,7,11,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step138726 : Forces 14 118 14 [1,3,12,0,9,10,7,11,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138727 : Forces 14 118 14 [1,3,12,0,9,10,7,11,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step97506 : Forces 14 118 13 [1,3,12,0,9,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138726⟩, True.intro⟩, step138727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138728 : Forces 14 118 14 [1,3,0,12,9,10,7,11,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138729 : Forces 14 118 14 [1,3,13,12,9,10,7,11,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step138730 : Forces 14 118 14 [1,3,0,12,9,10,7,11,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138731 : Forces 14 118 14 [1,3,0,12,9,10,7,11,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step97507 : Forces 14 118 13 [1,3,0,12,9,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138730⟩, True.intro⟩, step138731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97508 : Forces 14 118 13 [1,3,0,0,9,10,7,11,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97509 : Forces 14 118 13 [1,3,0,0,9,10,7,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56805 : Forces 14 118 12 [1,3,0,0,9,10,7,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97506⟩, step97507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97508⟩, True.intro⟩, step97509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97510 : Forces 14 118 13 [1,3,0,0,9,10,7,0,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97511 : Forces 14 118 13 [1,3,12,0,9,10,7,0,11,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step97512 : Forces 14 118 13 [1,3,0,12,9,10,7,0,11,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97513 : Forces 14 118 13 [1,3,0,0,9,10,7,12,11,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97514 : Forces 14 118 13 [1,3,0,0,9,10,7,0,11,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56806 : Forces 14 118 12 [1,3,0,0,9,10,7,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97511⟩, step97512⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97513⟩, True.intro⟩, True.intro⟩, step97514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56807 : Forces 14 118 12 [1,3,0,0,9,10,7,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step30654 : Forces 14 118 11 [1,3,0,0,9,10,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56803⟩, step56804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56805⟩, step56806⟩, True.intro⟩, step56807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56808 : Forces 14 118 12 [1,3,0,0,9,0,7,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step97515 : Forces 14 118 13 [1,3,11,0,9,0,7,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step97516 : Forces 14 118 13 [1,3,11,12,9,0,7,10,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step138732 : Forces 14 118 14 [1,3,11,0,9,12,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138733 : Forces 14 118 14 [1,3,11,13,9,12,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step138734 : Forces 14 118 14 [1,3,11,0,9,12,7,10,13,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step138735 : Forces 14 118 14 [1,3,11,0,9,12,7,10,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97517 : Forces 14 118 13 [1,3,11,0,9,12,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138734⟩, True.intro⟩, step138735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97518 : Forces 14 118 13 [1,3,11,0,9,0,7,10,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97519 : Forces 14 118 13 [1,3,11,0,9,0,7,10,0,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56809 : Forces 14 118 12 [1,3,11,0,9,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97516⟩, True.intro⟩, step97517⟩, True.intro⟩, True.intro⟩, step97518⟩, True.intro⟩, step97519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97520 : Forces 14 118 13 [1,3,0,11,9,0,7,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97521 : Forces 14 118 13 [1,3,12,11,9,0,7,10,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step138736 : Forces 14 118 14 [1,3,0,11,9,12,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138737 : Forces 14 118 14 [1,3,13,11,9,12,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138738 : Forces 14 118 14 [1,3,0,11,9,12,7,10,13,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step138739 : Forces 14 118 14 [1,3,0,11,9,12,7,10,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97522 : Forces 14 118 13 [1,3,0,11,9,12,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138738⟩, True.intro⟩, step138739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97523 : Forces 14 118 13 [1,3,0,11,9,0,7,10,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97524 : Forces 14 118 13 [1,3,0,11,9,0,7,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56810 : Forces 14 118 12 [1,3,0,11,9,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97521⟩, True.intro⟩, True.intro⟩, step97522⟩, True.intro⟩, True.intro⟩, step97523⟩, True.intro⟩, step97524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97525 : Forces 14 118 13 [1,3,0,0,9,11,7,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step138740 : Forces 14 118 14 [1,3,12,0,9,11,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138741 : Forces 14 118 14 [1,3,12,13,9,11,7,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step138742 : Forces 14 118 14 [1,3,12,0,9,11,7,10,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138743 : Forces 14 118 14 [1,3,12,0,9,11,7,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step97526 : Forces 14 118 13 [1,3,12,0,9,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138742⟩, True.intro⟩, step138743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138744 : Forces 14 118 14 [1,3,0,12,9,11,7,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138745 : Forces 14 118 14 [1,3,13,12,9,11,7,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138746 : Forces 14 118 14 [1,3,0,12,9,11,7,10,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138747 : Forces 14 118 14 [1,3,0,12,9,11,7,10,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step97527 : Forces 14 118 13 [1,3,0,12,9,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138746⟩, True.intro⟩, step138747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97528 : Forces 14 118 13 [1,3,0,0,9,11,7,10,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97529 : Forces 14 118 13 [1,3,0,0,9,11,7,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56811 : Forces 14 118 12 [1,3,0,0,9,11,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97526⟩, step97527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97528⟩, True.intro⟩, step97529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56812 : Forces 14 118 12 [1,3,0,0,9,0,7,10,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a90628f2c518828c2)] ?_
  decide +kernel

theorem step56813 : Forces 14 118 12 [1,3,0,0,9,0,7,10,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30655 : Forces 14 118 11 [1,3,0,0,9,0,7,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56809⟩, step56810⟩, True.intro⟩, step56811⟩, True.intro⟩, True.intro⟩, step56812⟩, True.intro⟩, step56813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56814 : Forces 14 118 12 [1,3,0,0,9,0,7,0,10,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56815 : Forces 14 118 12 [1,3,11,0,9,0,7,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56816 : Forces 14 118 12 [1,3,0,11,9,0,7,0,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step97530 : Forces 14 118 13 [1,3,0,0,9,11,7,0,10,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97531 : Forces 14 118 13 [1,3,12,0,9,11,7,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step97532 : Forces 14 118 13 [1,3,0,12,9,11,7,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97533 : Forces 14 118 13 [1,3,0,0,9,11,7,12,10,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97534 : Forces 14 118 13 [1,3,0,0,9,11,7,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step56817 : Forces 14 118 12 [1,3,0,0,9,11,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step97530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97531⟩, step97532⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97533⟩, True.intro⟩, True.intro⟩, step97534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56818 : Forces 14 118 12 [1,3,0,0,9,0,7,11,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a90628f2c518828c2)] ?_
  decide +kernel

theorem step56819 : Forces 14 118 12 [1,3,0,0,9,0,7,0,10,5,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30656 : Forces 14 118 11 [1,3,0,0,9,0,7,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step56814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56815⟩, step56816⟩, True.intro⟩, step56817⟩, True.intro⟩, step56818⟩, True.intro⟩, True.intro⟩, step56819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30657 : Forces 14 118 11 [1,3,0,0,9,0,7,0,0,5,10,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1b5ca41c890628f2c518828c2),(1429,p 0x154c841c78e628b1c318818c2),(476,p 0x55121070c630b1c318818c2)] ?_
  decide +kernel

theorem step16596 : Forces 14 118 10 [1,3,0,0,9,0,7,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30652⟩, step30653⟩, True.intro⟩, step30654⟩, True.intro⟩, step30655⟩, step30656⟩, True.intro⟩, step30657⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
