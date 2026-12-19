import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31945 : Forces 14 118 11 [1,3,0,0,6,0,0,0,9,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step59220 : Forces 14 118 12 [1,3,10,0,6,0,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step59221 : Forces 14 118 12 [1,3,10,11,6,0,0,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step59222 : Forces 14 118 12 [1,3,10,0,6,11,0,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step101634 : Forces 14 118 13 [1,3,10,0,6,0,11,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step101635 : Forces 14 118 13 [1,3,10,12,6,0,11,0,9,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step176182 : Forces 14 118 16 [1,3,10,0,6,12,11,0,9,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176183 : Forces 14 118 16 [1,3,10,15,6,12,11,0,9,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step182252 : Forces 14 118 17 [1,3,10,0,6,12,11,15,9,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182253 : Forces 14 118 17 [1,3,10,16,6,12,11,15,9,8,0,5,2] [] Required := by
  refine collision 2 5 7 10 32 ?_
  decide +kernel

theorem step182254 : Forces 14 118 17 [1,3,10,0,6,12,11,15,9,8,16,5,2] [] Required := by
  refine collision 5 7 10 13 23 ?_
  decide +kernel

theorem step176184 : Forces 14 118 16 [1,3,10,0,6,12,11,15,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step182252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176185 : Forces 14 118 16 [1,3,10,0,6,12,11,0,9,8,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step165696 : Forces 14 118 15 [1,3,10,0,6,12,11,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step176182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176184⟩, True.intro⟩, True.intro⟩, step176185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141988 : Forces 14 118 14 [1,3,10,0,6,12,11,0,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165696
  decide +kernel

theorem step101636 : Forces 14 118 13 [1,3,10,0,6,12,11,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141988
  decide +kernel

theorem step101637 : Forces 14 118 13 [1,3,10,0,6,0,11,12,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step101638 : Forces 14 118 13 [1,3,10,0,6,0,11,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59223 : Forces 14 118 12 [1,3,10,0,6,0,11,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101635⟩, True.intro⟩, step101636⟩, True.intro⟩, step101637⟩, True.intro⟩, True.intro⟩, step101638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101639 : Forces 14 118 13 [1,3,10,0,6,0,0,11,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101640 : Forces 14 118 13 [1,3,10,12,6,0,0,11,9,8,0,5,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step176186 : Forces 14 118 16 [1,3,10,0,6,12,0,11,9,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176187 : Forces 14 118 16 [1,3,10,15,6,12,0,11,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182255 : Forces 14 118 17 [1,3,10,0,6,12,15,11,9,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182256 : Forces 14 118 17 [1,3,10,16,6,12,15,11,9,8,0,5,2] [] Required := by
  refine collision 1 5 6 9 35 ?_
  decide +kernel

theorem step182257 : Forces 14 118 17 [1,3,10,0,6,12,15,11,9,8,16,5,2] [] Required := by
  refine collision 5 8 8 12 38 ?_
  decide +kernel

theorem step176188 : Forces 14 118 16 [1,3,10,0,6,12,15,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step182255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176189 : Forces 14 118 16 [1,3,10,0,6,12,0,11,9,8,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165697 : Forces 14 118 15 [1,3,10,0,6,12,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step176186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176187⟩, True.intro⟩, True.intro⟩, step176188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141989 : Forces 14 118 14 [1,3,10,0,6,12,0,11,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165697
  decide +kernel

theorem step101641 : Forces 14 118 13 [1,3,10,0,6,12,0,11,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141989
  decide +kernel

theorem step101642 : Forces 14 118 13 [1,3,10,0,6,0,12,11,9,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step101643 : Forces 14 118 13 [1,3,10,0,6,0,0,11,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59224 : Forces 14 118 12 [1,3,10,0,6,0,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101640⟩, True.intro⟩, step101641⟩, step101642⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59225 : Forces 14 118 12 [1,3,10,0,6,0,0,0,9,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55344731468841842082102)] ?_
  decide +kernel

theorem step31946 : Forces 14 118 11 [1,3,10,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step59220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59221⟩, True.intro⟩, step59222⟩, step59223⟩, step59224⟩, True.intro⟩, True.intro⟩, step59225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31947 : Forces 14 118 11 [1,3,0,10,6,0,0,0,9,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step59226 : Forces 14 118 12 [1,3,0,0,6,10,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step101644 : Forces 14 118 13 [1,3,11,0,6,10,0,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step101645 : Forces 14 118 13 [1,3,11,12,6,10,0,0,9,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step141990 : Forces 14 118 14 [1,3,11,0,6,10,12,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141991 : Forces 14 118 14 [1,3,11,13,6,10,12,0,9,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step141992 : Forces 14 118 14 [1,3,11,0,6,10,12,13,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step141993 : Forces 14 118 14 [1,3,11,0,6,10,12,0,9,8,13,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step101646 : Forces 14 118 13 [1,3,11,0,6,10,12,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step141990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141992⟩, True.intro⟩, True.intro⟩, step141993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141994 : Forces 14 118 14 [1,3,11,0,6,10,0,12,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step141995 : Forces 14 118 14 [1,3,11,13,6,10,0,12,9,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step141996 : Forces 14 118 14 [1,3,11,0,6,10,13,12,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step141997 : Forces 14 118 14 [1,3,11,0,6,10,0,12,9,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step101647 : Forces 14 118 13 [1,3,11,0,6,10,0,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step141994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141995⟩, True.intro⟩, True.intro⟩, step141996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101648 : Forces 14 118 13 [1,3,11,0,6,10,0,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59227 : Forces 14 118 12 [1,3,11,0,6,10,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101645⟩, True.intro⟩, True.intro⟩, step101646⟩, step101647⟩, True.intro⟩, True.intro⟩, step101648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59228 : Forces 14 118 12 [1,3,0,11,6,10,0,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step101649 : Forces 14 118 13 [1,3,0,0,6,10,11,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step101650 : Forces 14 118 13 [1,3,12,0,6,10,11,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101651 : Forces 14 118 13 [1,3,0,12,6,10,11,0,9,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step101652 : Forces 14 118 13 [1,3,0,0,6,10,11,12,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101653 : Forces 14 118 13 [1,3,0,0,6,10,11,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59229 : Forces 14 118 12 [1,3,0,0,6,10,11,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101650⟩, step101651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101652⟩, True.intro⟩, True.intro⟩, step101653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101654 : Forces 14 118 13 [1,3,0,0,6,10,0,11,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101655 : Forces 14 118 13 [1,3,12,0,6,10,0,11,9,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step101656 : Forces 14 118 13 [1,3,0,12,6,10,0,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step101657 : Forces 14 118 13 [1,3,0,0,6,10,12,11,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step101658 : Forces 14 118 13 [1,3,0,0,6,10,0,11,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59230 : Forces 14 118 12 [1,3,0,0,6,10,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101655⟩, step101656⟩, True.intro⟩, True.intro⟩, step101657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59231 : Forces 14 118 12 [1,3,0,0,6,10,0,0,9,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31948 : Forces 14 118 11 [1,3,0,0,6,10,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step59226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59227⟩, step59228⟩, True.intro⟩, True.intro⟩, step59229⟩, step59230⟩, True.intro⟩, True.intro⟩, step59231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59232 : Forces 14 118 12 [1,3,0,0,6,0,10,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step101659 : Forces 14 118 13 [1,3,11,0,6,0,10,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step101660 : Forces 14 118 13 [1,3,11,12,6,0,10,0,9,8,0,5,2] [] Required := by
  refine priced 10002 [(31,p 0x6cd5a86ad25ca41ca9062873103186),(550,p 0x6cd5a86ad25ca41c99062873103186),(31,p 0x366ad435692a520e4c83143188),(168,p 0x366ad431692a4a0e4473143188),(321,p 0x1b356a2a4a0e4473143188),(107,p 0xd9ab515210722398a),(31,p 0x8420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step141998 : Forces 14 118 14 [1,3,11,0,6,12,10,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141999 : Forces 14 118 14 [1,3,11,13,6,12,10,0,9,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step142000 : Forces 14 118 14 [1,3,11,0,6,12,10,13,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step142001 : Forces 14 118 14 [1,3,11,0,6,12,10,0,9,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101661 : Forces 14 118 13 [1,3,11,0,6,12,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step141998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142000⟩, True.intro⟩, True.intro⟩, step142001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142002 : Forces 14 118 14 [1,3,11,0,6,0,10,12,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step142003 : Forces 14 118 14 [1,3,11,13,6,0,10,12,9,8,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a85ad24483143188),(527,p 0x366ad44483143188),(526,p 0x1b356a22398a)] ?_
  decide +kernel

theorem step142004 : Forces 14 118 14 [1,3,11,0,6,13,10,12,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step142005 : Forces 14 118 14 [1,3,11,0,6,0,10,12,9,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step101662 : Forces 14 118 13 [1,3,11,0,6,0,10,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step142002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142003⟩, True.intro⟩, step142004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101663 : Forces 14 118 13 [1,3,11,0,6,0,10,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59233 : Forces 14 118 12 [1,3,11,0,6,0,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101660⟩, True.intro⟩, step101661⟩, True.intro⟩, step101662⟩, True.intro⟩, True.intro⟩, step101663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59234 : Forces 14 118 12 [1,3,0,11,6,0,10,0,9,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step59235 : Forces 14 118 12 [1,3,0,0,6,11,10,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step101664 : Forces 14 118 13 [1,3,0,0,6,0,10,11,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step142006 : Forces 14 118 14 [1,3,12,0,6,0,10,11,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step142007 : Forces 14 118 14 [1,3,12,13,6,0,10,11,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step165698 : Forces 14 118 15 [1,3,12,0,6,13,10,11,9,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165699 : Forces 14 118 15 [1,3,12,14,6,13,10,11,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step165700 : Forces 14 118 15 [1,3,12,0,6,13,10,11,9,8,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step142008 : Forces 14 118 14 [1,3,12,0,6,13,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step165698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142009 : Forces 14 118 14 [1,3,12,0,6,0,10,11,9,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step101665 : Forces 14 118 13 [1,3,12,0,6,0,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step142006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142007⟩, True.intro⟩, step142008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101666 : Forces 14 118 13 [1,3,0,12,6,0,10,11,9,8,0,5,2] [] Required := by
  refine priced 10001 [(108,p 0xd9ab50d5a46ad0549314418834618830c2),(645,p 0xd9ab50d5a45ad04c831439882c518828c2),(322,p 0x6cd5a85ad244831439882c518828c2)] ?_
  decide +kernel

theorem step101667 : Forces 14 118 13 [1,3,0,0,6,12,10,11,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step101668 : Forces 14 118 13 [1,3,0,0,6,0,10,11,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step59236 : Forces 14 118 12 [1,3,0,0,6,0,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101665⟩, step101666⟩, True.intro⟩, step101667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59237 : Forces 14 118 12 [1,3,0,0,6,0,10,0,9,8,11,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step31949 : Forces 14 118 11 [1,3,0,0,6,0,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step59232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59233⟩, step59234⟩, True.intro⟩, step59235⟩, True.intro⟩, step59236⟩, True.intro⟩, True.intro⟩, step59237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59238 : Forces 14 118 12 [1,3,0,0,6,0,0,10,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a990628f34518828c2),(2,p 0x1b356a2688e628d24418820c2),(2,p 0x356b2278c62891c318818c2)] ?_
  decide +kernel

theorem step101669 : Forces 14 118 13 [1,3,11,0,6,0,0,10,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step101670 : Forces 14 118 13 [1,3,11,12,6,0,0,10,9,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step142010 : Forces 14 118 14 [1,3,11,0,6,12,0,10,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step142011 : Forces 14 118 14 [1,3,11,13,6,12,0,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step182258 : Forces 14 118 17 [1,3,11,0,6,12,13,10,9,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182259 : Forces 14 118 17 [1,3,11,16,6,12,13,10,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 27 ?_
  decide +kernel

theorem step182260 : Forces 14 118 17 [1,3,11,0,6,12,13,10,9,8,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176190 : Forces 14 118 16 [1,3,11,0,6,12,13,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step182258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165701 : Forces 14 118 15 [1,3,11,0,6,12,13,10,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176190
  decide +kernel

theorem step142012 : Forces 14 118 14 [1,3,11,0,6,12,13,10,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165701
  decide +kernel

theorem step142013 : Forces 14 118 14 [1,3,11,0,6,12,0,10,9,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101671 : Forces 14 118 13 [1,3,11,0,6,12,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step142010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142011⟩, True.intro⟩, True.intro⟩, step142012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142014 : Forces 14 118 14 [1,3,11,0,6,0,12,10,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step142015 : Forces 14 118 14 [1,3,11,13,6,0,12,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step142016 : Forces 14 118 14 [1,3,11,0,6,13,12,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142017 : Forces 14 118 14 [1,3,11,0,6,0,12,10,9,8,13,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x4c831468a41852082902),(526,p 0x3c63142108)] ?_
  decide +kernel

theorem step101672 : Forces 14 118 13 [1,3,11,0,6,0,12,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step142014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142015⟩, True.intro⟩, step142016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101673 : Forces 14 118 13 [1,3,11,0,6,0,0,10,9,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59239 : Forces 14 118 12 [1,3,11,0,6,0,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101670⟩, True.intro⟩, step101671⟩, step101672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59240 : Forces 14 118 12 [1,3,0,11,6,0,0,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step59241 : Forces 14 118 12 [1,3,0,0,6,11,0,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step101674 : Forces 14 118 13 [1,3,0,0,6,0,11,10,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step142018 : Forces 14 118 14 [1,3,12,0,6,0,11,10,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step142019 : Forces 14 118 14 [1,3,12,13,6,0,11,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step142020 : Forces 14 118 14 [1,3,12,0,6,13,11,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step142021 : Forces 14 118 14 [1,3,12,0,6,0,11,10,9,8,13,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step101675 : Forces 14 118 13 [1,3,12,0,6,0,11,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step142018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142019⟩, True.intro⟩, step142020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101676 : Forces 14 118 13 [1,3,0,12,6,0,11,10,9,8,0,5,2] [] Required := by
  refine priced 10001 [(108,p 0xd9ab50d5a46ad0549314418834618830c2),(645,p 0xd9ab50d5a45ad04c831439882c518828c2),(322,p 0x6cd5a85ad244831439882c518828c2)] ?_
  decide +kernel

theorem step142022 : Forces 14 118 14 [1,3,0,0,6,12,11,10,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142023 : Forces 14 118 14 [1,3,13,0,6,12,11,10,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step142024 : Forces 14 118 14 [1,3,0,13,6,12,11,10,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step142025 : Forces 14 118 14 [1,3,0,0,6,12,11,10,9,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101677 : Forces 14 118 13 [1,3,0,0,6,12,11,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step142022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142023⟩, step142024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101678 : Forces 14 118 13 [1,3,0,0,6,0,11,10,9,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59242 : Forces 14 118 12 [1,3,0,0,6,0,11,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step101674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101675⟩, step101676⟩, True.intro⟩, step101677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59243 : Forces 14 118 12 [1,3,0,0,6,0,0,10,9,8,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step31950 : Forces 14 118 11 [1,3,0,0,6,0,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step59238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59239⟩, step59240⟩, True.intro⟩, step59241⟩, step59242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31951 : Forces 14 118 11 [1,3,0,0,6,0,0,0,9,8,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17358 : Forces 14 118 10 [1,3,0,0,6,0,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step31945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31946⟩, step31947⟩, True.intro⟩, step31948⟩, step31949⟩, step31950⟩, True.intro⟩, True.intro⟩, step31951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17359 : Forces 14 118 10 [1,3,0,0,6,0,0,0,0,8,9,5,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step17360 : Forces 14 118 10 [1,3,0,0,6,0,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa990628f34518828c2),(2,p 0xdaaaa688e628d24418820c2),(2,p 0xaa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step17361 : Forces 14 118 10 [1,3,9,0,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step17362 : Forces 14 118 10 [1,3,0,9,6,0,0,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step17363 : Forces 14 118 10 [1,3,0,0,6,9,0,0,0,0,8,5,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step31952 : Forces 14 118 11 [1,3,0,0,6,0,9,0,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31953 : Forces 14 118 11 [1,3,10,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step59244 : Forces 14 118 12 [1,3,0,10,6,0,9,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step59245 : Forces 14 118 12 [1,3,11,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step59246 : Forces 14 118 12 [1,3,0,10,6,11,9,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xdae9928388418420a2c518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step101679 : Forces 14 118 13 [1,3,0,10,6,0,9,11,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101680 : Forces 14 118 13 [1,3,12,10,6,0,9,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step101681 : Forces 14 118 13 [1,3,0,10,6,12,9,11,0,0,8,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x1b5c94a04a4e2c518828c2),(3333,p 0x2a4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step165702 : Forces 14 118 15 [1,3,0,10,6,0,9,11,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165703 : Forces 14 118 15 [1,3,14,10,6,0,9,11,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step165704 : Forces 14 118 15 [1,3,0,10,6,14,9,11,12,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165705 : Forces 14 118 15 [1,3,0,10,6,0,9,11,12,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142026 : Forces 14 118 14 [1,3,0,10,6,0,9,11,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165703⟩, True.intro⟩, True.intro⟩, step165704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101682 : Forces 14 118 13 [1,3,0,10,6,0,9,11,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142026
  decide +kernel

theorem step101683 : Forces 14 118 13 [1,3,0,10,6,0,9,11,0,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59247 : Forces 14 118 12 [1,3,0,10,6,0,9,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step101679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101680⟩, True.intro⟩, True.intro⟩, step101681⟩, True.intro⟩, True.intro⟩, step101682⟩, step101683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101684 : Forces 14 118 13 [1,3,0,10,6,0,9,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101685 : Forces 14 118 13 [1,3,12,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step101686 : Forces 14 118 13 [1,3,0,10,6,12,9,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928388418420a2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step165706 : Forces 14 118 15 [1,3,0,10,6,0,9,12,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165707 : Forces 14 118 15 [1,3,14,10,6,0,9,12,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step165708 : Forces 14 118 15 [1,3,0,10,6,14,9,12,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step165709 : Forces 14 118 15 [1,3,0,10,6,0,9,12,11,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142027 : Forces 14 118 14 [1,3,0,10,6,0,9,12,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165707⟩, True.intro⟩, True.intro⟩, step165708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101687 : Forces 14 118 13 [1,3,0,10,6,0,9,12,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142027
  decide +kernel

theorem step101688 : Forces 14 118 13 [1,3,0,10,6,0,9,0,11,12,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step59248 : Forces 14 118 12 [1,3,0,10,6,0,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step101684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101685⟩, True.intro⟩, True.intro⟩, step101686⟩, True.intro⟩, step101687⟩, True.intro⟩, step101688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59249 : Forces 14 118 12 [1,3,0,10,6,0,9,0,0,11,8,5,2] [] Required := by
  refine priced 33 [(1,p 0xdae520e4c831439882c518828c2),(2,p 0xdaa4a0e44831439882c518828c2),(2,p 0x55321071e398a1c318818c2)] ?_
  decide +kernel

theorem step31954 : Forces 14 118 11 [1,3,0,10,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step59244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59245⟩, True.intro⟩, True.intro⟩, step59246⟩, True.intro⟩, step59247⟩, step59248⟩, step59249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59250 : Forces 14 118 12 [1,3,0,0,6,10,9,0,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e250610828f34518828c2),(2,p 0x1b555250710830d24418820c2),(2,p 0xaa699083891c318818c2)] ?_
  decide +kernel

theorem step59251 : Forces 14 118 12 [1,3,11,0,6,10,9,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step59252 : Forces 14 118 12 [1,3,0,11,6,10,9,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xdae9928388418420a2c518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step59253 : Forces 14 118 12 [1,3,0,0,6,10,9,11,0,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step101689 : Forces 14 118 13 [1,3,0,0,6,10,9,0,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step101690 : Forces 14 118 13 [1,3,12,0,6,10,9,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step101691 : Forces 14 118 13 [1,3,0,12,6,10,9,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step101692 : Forces 14 118 13 [1,3,0,0,6,10,9,12,11,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x16a50b1c318818c2),(3334,p 0xa5282108)] ?_
  decide +kernel

theorem step101693 : Forces 14 118 13 [1,3,0,0,6,10,9,0,11,12,8,5,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step59254 : Forces 14 118 12 [1,3,0,0,6,10,9,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step101689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101690⟩, step101691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101692⟩, True.intro⟩, step101693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59255 : Forces 14 118 12 [1,3,0,0,6,10,9,0,0,11,8,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step31955 : Forces 14 118 11 [1,3,0,0,6,10,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step59250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59251⟩, step59252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59253⟩, step59254⟩, step59255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59256 : Forces 14 118 12 [1,3,0,0,6,0,9,10,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step59257 : Forces 14 118 12 [1,3,11,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step101694 : Forces 14 118 13 [1,3,0,11,6,0,9,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101695 : Forces 14 118 13 [1,3,12,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165710 : Forces 14 118 15 [1,3,0,11,6,12,9,10,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step165711 : Forces 14 118 15 [1,3,14,11,6,12,9,10,0,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step182261 : Forces 14 118 17 [1,3,0,11,6,12,9,10,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182262 : Forces 14 118 17 [1,3,16,11,6,12,9,10,14,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step182263 : Forces 14 118 17 [1,3,0,11,6,12,9,10,14,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176191 : Forces 14 118 16 [1,3,0,11,6,12,9,10,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165712 : Forces 14 118 15 [1,3,0,11,6,12,9,10,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176191
  decide +kernel

theorem step165713 : Forces 14 118 15 [1,3,0,11,6,12,9,10,0,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142028 : Forces 14 118 14 [1,3,0,11,6,12,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step165710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165712⟩, step165713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101696 : Forces 14 118 13 [1,3,0,11,6,12,9,10,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142028
  decide +kernel

theorem step165714 : Forces 14 118 15 [1,3,0,11,6,0,9,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165715 : Forces 14 118 15 [1,3,14,11,6,0,9,10,12,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165716 : Forces 14 118 15 [1,3,0,11,6,14,9,10,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165717 : Forces 14 118 15 [1,3,0,11,6,0,9,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step142029 : Forces 14 118 14 [1,3,0,11,6,0,9,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165715⟩, True.intro⟩, True.intro⟩, step165716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101697 : Forces 14 118 13 [1,3,0,11,6,0,9,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142029
  decide +kernel

theorem step165718 : Forces 14 118 15 [1,3,0,11,6,0,9,10,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165719 : Forces 14 118 15 [1,3,14,11,6,0,9,10,0,12,8,5,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step165720 : Forces 14 118 15 [1,3,0,11,6,14,9,10,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step165721 : Forces 14 118 15 [1,3,0,11,6,0,9,10,14,12,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step142030 : Forces 14 118 14 [1,3,0,11,6,0,9,10,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step165718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165719⟩, True.intro⟩, True.intro⟩, step165720⟩, True.intro⟩, True.intro⟩, step165721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101698 : Forces 14 118 13 [1,3,0,11,6,0,9,10,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142030
  decide +kernel

theorem step59258 : Forces 14 118 12 [1,3,0,11,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step101694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101695⟩, True.intro⟩, True.intro⟩, step101696⟩, True.intro⟩, True.intro⟩, step101697⟩, step101698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101699 : Forces 14 118 13 [1,3,0,0,6,11,9,10,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step101700 : Forces 14 118 13 [1,3,12,0,6,11,9,10,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step101701 : Forces 14 118 13 [1,3,0,12,6,11,9,10,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step165722 : Forces 14 118 15 [1,3,0,0,6,11,9,10,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165723 : Forces 14 118 15 [1,3,14,0,6,11,9,10,12,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step165724 : Forces 14 118 15 [1,3,0,14,6,11,9,10,12,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165725 : Forces 14 118 15 [1,3,0,0,6,11,9,10,12,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step142031 : Forces 14 118 14 [1,3,0,0,6,11,9,10,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step165722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165723⟩, step165724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101702 : Forces 14 118 13 [1,3,0,0,6,11,9,10,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142031
  decide +kernel

theorem step101703 : Forces 14 118 13 [1,3,0,0,6,11,9,10,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step59259 : Forces 14 118 12 [1,3,0,0,6,11,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step101699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101700⟩, step101701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101702⟩, step101703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101704 : Forces 14 118 13 [1,3,0,0,6,0,9,10,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101705 : Forces 14 118 13 [1,3,12,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165726 : Forces 14 118 15 [1,3,0,12,6,0,9,10,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165727 : Forces 14 118 15 [1,3,14,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step182264 : Forces 14 118 17 [1,3,0,12,6,14,9,10,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182265 : Forces 14 118 17 [1,3,16,12,6,14,9,10,11,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182266 : Forces 14 118 17 [1,3,0,12,6,14,9,10,11,16,8,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step176192 : Forces 14 118 16 [1,3,0,12,6,14,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165728 : Forces 14 118 15 [1,3,0,12,6,14,9,10,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176192
  decide +kernel

theorem step182267 : Forces 14 118 17 [1,3,0,12,6,0,9,10,11,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step182268 : Forces 14 118 17 [1,3,16,12,6,0,9,10,11,14,8,5,2] [] Required := by
  refine collision 0 5 8 12 38 ?_
  decide +kernel

theorem step182269 : Forces 14 118 17 [1,3,0,12,6,16,9,10,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step176193 : Forces 14 118 16 [1,3,0,12,6,0,9,10,11,14,8,5,2] [] Required := by
  refine splitGap ?_ step182267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182268⟩, True.intro⟩, True.intro⟩, step182269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165729 : Forces 14 118 15 [1,3,0,12,6,0,9,10,11,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176193
  decide +kernel

theorem step142032 : Forces 14 118 14 [1,3,0,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step165726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165727⟩, True.intro⟩, True.intro⟩, step165728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101706 : Forces 14 118 13 [1,3,0,12,6,0,9,10,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142032
  decide +kernel

theorem step101707 : Forces 14 118 13 [1,3,0,0,6,12,9,10,11,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101708 : Forces 14 118 13 [1,3,0,0,6,0,9,10,11,12,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step59260 : Forces 14 118 12 [1,3,0,0,6,0,9,10,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step101704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101705⟩, step101706⟩, True.intro⟩, step101707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59261 : Forces 14 118 12 [1,3,0,0,6,0,9,10,0,11,8,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step31956 : Forces 14 118 11 [1,3,0,0,6,0,9,10,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step59256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59257⟩, step59258⟩, True.intro⟩, step59259⟩, True.intro⟩, True.intro⟩, step59260⟩, step59261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59262 : Forces 14 118 12 [1,3,0,0,6,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step59263 : Forces 14 118 12 [1,3,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step101709 : Forces 14 118 13 [1,3,0,11,6,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101710 : Forces 14 118 13 [1,3,12,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165730 : Forces 14 118 15 [1,3,0,11,6,12,9,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165731 : Forces 14 118 15 [1,3,14,11,6,12,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step182270 : Forces 14 118 17 [1,3,0,11,6,12,9,14,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182271 : Forces 14 118 17 [1,3,16,11,6,12,9,14,10,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 33 ?_
  decide +kernel

theorem step182272 : Forces 14 118 17 [1,3,0,11,6,12,9,14,10,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176194 : Forces 14 118 16 [1,3,0,11,6,12,9,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165732 : Forces 14 118 15 [1,3,0,11,6,12,9,14,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176194
  decide +kernel

theorem step165733 : Forces 14 118 15 [1,3,0,11,6,12,9,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142033 : Forces 14 118 14 [1,3,0,11,6,12,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165732⟩, True.intro⟩, step165733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101711 : Forces 14 118 13 [1,3,0,11,6,12,9,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142033
  decide +kernel

theorem step165734 : Forces 14 118 15 [1,3,0,11,6,0,9,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165735 : Forces 14 118 15 [1,3,14,11,6,0,9,12,10,0,8,5,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step165736 : Forces 14 118 15 [1,3,0,11,6,14,9,12,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165737 : Forces 14 118 15 [1,3,0,11,6,0,9,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step142034 : Forces 14 118 14 [1,3,0,11,6,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165735⟩, True.intro⟩, True.intro⟩, step165736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101712 : Forces 14 118 13 [1,3,0,11,6,0,9,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142034
  decide +kernel

theorem step101713 : Forces 14 118 13 [1,3,0,11,6,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step59264 : Forces 14 118 12 [1,3,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step101709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101710⟩, True.intro⟩, True.intro⟩, step101711⟩, True.intro⟩, step101712⟩, True.intro⟩, step101713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101714 : Forces 14 118 13 [1,3,0,0,6,11,9,0,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step101715 : Forces 14 118 13 [1,3,12,0,6,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165738 : Forces 14 118 15 [1,3,0,12,6,11,9,0,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step165739 : Forces 14 118 15 [1,3,14,12,6,11,9,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step182273 : Forces 14 118 17 [1,3,0,12,6,11,9,14,10,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182274 : Forces 14 118 17 [1,3,16,12,6,11,9,14,10,0,8,5,2] [] Required := by
  refine collision 2 5 5 8 34 ?_
  decide +kernel

theorem step182275 : Forces 14 118 17 [1,3,0,12,6,11,9,14,10,16,8,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step176195 : Forces 14 118 16 [1,3,0,12,6,11,9,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step182273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165740 : Forces 14 118 15 [1,3,0,12,6,11,9,14,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176195
  decide +kernel

theorem step165741 : Forces 14 118 15 [1,3,0,12,6,11,9,0,10,14,8,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step142035 : Forces 14 118 14 [1,3,0,12,6,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165740⟩, True.intro⟩, step165741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101716 : Forces 14 118 13 [1,3,0,12,6,11,9,0,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142035
  decide +kernel

theorem step165742 : Forces 14 118 15 [1,3,0,0,6,11,9,12,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step165743 : Forces 14 118 15 [1,3,14,0,6,11,9,12,10,0,8,5,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step165744 : Forces 14 118 15 [1,3,0,14,6,11,9,12,10,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step165745 : Forces 14 118 15 [1,3,0,0,6,11,9,12,10,14,8,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step142036 : Forces 14 118 14 [1,3,0,0,6,11,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165743⟩, step165744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101717 : Forces 14 118 13 [1,3,0,0,6,11,9,12,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142036
  decide +kernel

theorem step101718 : Forces 14 118 13 [1,3,0,0,6,11,9,0,10,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step59265 : Forces 14 118 12 [1,3,0,0,6,11,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step101714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101715⟩, step101716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101717⟩, True.intro⟩, step101718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101719 : Forces 14 118 13 [1,3,0,0,6,0,9,11,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step101720 : Forces 14 118 13 [1,3,12,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step165746 : Forces 14 118 15 [1,3,0,12,6,0,9,11,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step165747 : Forces 14 118 15 [1,3,14,12,6,0,9,11,10,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step165748 : Forces 14 118 15 [1,3,0,12,6,14,9,11,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step165749 : Forces 14 118 15 [1,3,0,12,6,0,9,11,10,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step142037 : Forces 14 118 14 [1,3,0,12,6,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step165746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165747⟩, True.intro⟩, True.intro⟩, step165748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101721 : Forces 14 118 13 [1,3,0,12,6,0,9,11,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step142037
  decide +kernel

theorem step101722 : Forces 14 118 13 [1,3,0,0,6,12,9,11,10,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101723 : Forces 14 118 13 [1,3,0,0,6,0,9,11,10,12,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59266 : Forces 14 118 12 [1,3,0,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step101719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101720⟩, step101721⟩, True.intro⟩, step101722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59267 : Forces 14 118 12 [1,3,0,0,6,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step31957 : Forces 14 118 11 [1,3,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step59262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59263⟩, step59264⟩, True.intro⟩, step59265⟩, True.intro⟩, step59266⟩, True.intro⟩, step59267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31958 : Forces 14 118 11 [1,3,0,0,6,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b5ca41c890628f2c518828c2),(666,p 0x154c841c78e628b1c318818c2),(667,p 0x1544841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step17364 : Forces 14 118 10 [1,3,0,0,6,0,9,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step31952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31953⟩, step31954⟩, True.intro⟩, step31955⟩, True.intro⟩, step31956⟩, step31957⟩, step31958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
