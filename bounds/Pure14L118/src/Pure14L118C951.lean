import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11748 : Forces 14 118 9 [1,0,6,0,7,0,0,0,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f1883162882),(2,p 0x1b356a2aaa688e628d1083122082),(2,p 0xd5ac9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step40954 : Forces 14 118 11 [1,8,6,0,7,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step40955 : Forces 14 118 11 [1,8,6,10,7,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step78858 : Forces 14 118 12 [1,8,6,0,7,10,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78859 : Forces 14 118 12 [1,8,6,11,7,10,0,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step127172 : Forces 14 118 13 [1,8,6,0,7,10,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127173 : Forces 14 118 13 [1,8,6,12,7,10,11,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step157949 : Forces 14 118 14 [1,8,6,0,7,10,11,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157950 : Forces 14 118 14 [1,8,6,13,7,10,11,12,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step157951 : Forces 14 118 14 [1,8,6,0,7,10,11,12,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157952 : Forces 14 118 14 [1,8,6,0,7,10,11,12,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step127174 : Forces 14 118 13 [1,8,6,0,7,10,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157951⟩, True.intro⟩, step157952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127175 : Forces 14 118 13 [1,8,6,0,7,10,11,0,12,4,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab495290712830841468c41852082902),(1,p 0xd9ab5152107162106)] ?_
  decide +kernel

theorem step127176 : Forces 14 118 13 [1,8,6,0,7,10,11,0,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78860 : Forces 14 118 12 [1,8,6,0,7,10,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127174⟩, step127175⟩, True.intro⟩, step127176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127177 : Forces 14 118 13 [1,8,6,0,7,10,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127178 : Forces 14 118 13 [1,8,6,12,7,10,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step157953 : Forces 14 118 14 [1,8,6,0,7,10,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157954 : Forces 14 118 14 [1,8,6,13,7,10,12,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step157955 : Forces 14 118 14 [1,8,6,0,7,10,12,11,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step157956 : Forces 14 118 14 [1,8,6,0,7,10,12,11,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 13 22 ?_
  decide +kernel

theorem step127179 : Forces 14 118 13 [1,8,6,0,7,10,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157955⟩, True.intro⟩, step157956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127180 : Forces 14 118 13 [1,8,6,0,7,10,0,11,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step127181 : Forces 14 118 13 [1,8,6,0,7,10,0,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step78861 : Forces 14 118 12 [1,8,6,0,7,10,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127178⟩, True.intro⟩, True.intro⟩, step127179⟩, True.intro⟩, step127180⟩, True.intro⟩, step127181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78862 : Forces 14 118 12 [1,8,6,0,7,10,0,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78863 : Forces 14 118 12 [1,8,6,0,7,10,0,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40956 : Forces 14 118 11 [1,8,6,0,7,10,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78859⟩, True.intro⟩, True.intro⟩, step78860⟩, step78861⟩, step78862⟩, True.intro⟩, step78863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78864 : Forces 14 118 12 [1,8,6,0,7,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78865 : Forces 14 118 12 [1,8,6,11,7,0,10,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step127182 : Forces 14 118 13 [1,8,6,0,7,11,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127183 : Forces 14 118 13 [1,8,6,12,7,11,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step157957 : Forces 14 118 14 [1,8,6,0,7,11,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157958 : Forces 14 118 14 [1,8,6,13,7,11,10,12,0,4,0,3,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step184580 : Forces 14 118 17 [1,8,6,0,7,11,10,12,13,4,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184581 : Forces 14 118 17 [1,8,6,16,7,11,10,12,13,4,0,3,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step184582 : Forces 14 118 17 [1,8,6,0,7,11,10,12,13,4,16,3,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step180222 : Forces 14 118 16 [1,8,6,0,7,11,10,12,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step184580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172366 : Forces 14 118 15 [1,8,6,0,7,11,10,12,13,4,0,3,2] [] Required := by
  refine advance 0 3 ?_ step180222
  decide +kernel

theorem step157959 : Forces 14 118 14 [1,8,6,0,7,11,10,12,13,4,0,3,2] [] Required := by
  refine advance 1 3 ?_ step172366
  decide +kernel

theorem step157960 : Forces 14 118 14 [1,8,6,0,7,11,10,12,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127184 : Forces 14 118 13 [1,8,6,0,7,11,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157959⟩, True.intro⟩, step157960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127185 : Forces 14 118 13 [1,8,6,0,7,11,10,0,12,4,0,3,2] [] Required := by
  refine priced 33 [(3,p 0x1b356a1ab495290712830841468c41852082902),(1,p 0xd9ab5152107162106)] ?_
  decide +kernel

theorem step127186 : Forces 14 118 13 [1,8,6,0,7,11,10,0,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78866 : Forces 14 118 12 [1,8,6,0,7,11,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127184⟩, step127185⟩, True.intro⟩, step127186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78867 : Forces 14 118 12 [1,8,6,0,7,0,10,11,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step78868 : Forces 14 118 12 [1,8,6,0,7,0,10,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78869 : Forces 14 118 12 [1,8,6,0,7,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40957 : Forces 14 118 11 [1,8,6,0,7,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78865⟩, True.intro⟩, step78866⟩, True.intro⟩, step78867⟩, step78868⟩, True.intro⟩, step78869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78870 : Forces 14 118 12 [1,8,6,0,7,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78871 : Forces 14 118 12 [1,8,6,11,7,0,0,10,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step127187 : Forces 14 118 13 [1,8,6,0,7,11,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127188 : Forces 14 118 13 [1,8,6,12,7,11,0,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step157961 : Forces 14 118 14 [1,8,6,0,7,11,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157962 : Forces 14 118 14 [1,8,6,13,7,11,12,10,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step157963 : Forces 14 118 14 [1,8,6,0,7,11,12,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step157964 : Forces 14 118 14 [1,8,6,0,7,11,12,10,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127189 : Forces 14 118 13 [1,8,6,0,7,11,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157963⟩, True.intro⟩, step157964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127190 : Forces 14 118 13 [1,8,6,0,7,11,0,10,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step127191 : Forces 14 118 13 [1,8,6,0,7,11,0,10,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step78872 : Forces 14 118 12 [1,8,6,0,7,11,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127188⟩, True.intro⟩, True.intro⟩, step127189⟩, True.intro⟩, step127190⟩, True.intro⟩, step127191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78873 : Forces 14 118 12 [1,8,6,0,7,0,11,10,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step78874 : Forces 14 118 12 [1,8,6,0,7,0,0,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78875 : Forces 14 118 12 [1,8,6,0,7,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step40958 : Forces 14 118 11 [1,8,6,0,7,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78871⟩, True.intro⟩, step78872⟩, step78873⟩, True.intro⟩, step78874⟩, True.intro⟩, step78875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40959 : Forces 14 118 11 [1,8,6,0,7,0,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step40960 : Forces 14 118 11 [1,8,6,0,7,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step21855 : Forces 14 118 10 [1,8,6,0,7,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40955⟩, True.intro⟩, step40956⟩, step40957⟩, step40958⟩, step40959⟩, True.intro⟩, step40960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11749 : Forces 14 118 9 [1,8,6,0,7,0,0,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21855
  decide +kernel

theorem step11750 : Forces 14 118 9 [1,0,6,8,7,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c8314398818c3162882),(2,p 0x6cd5a8aaa9a2398a18c4122082),(2,p 0x6ad64d344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21856 : Forces 14 118 10 [1,0,6,0,7,8,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f1883162882),(2,p 0xd9ab51555320e60e728d1083122082),(2,p 0x356b269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21857 : Forces 14 118 10 [1,9,6,0,7,8,0,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step21858 : Forces 14 118 10 [1,0,6,9,7,8,0,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step21859 : Forces 14 118 10 [1,0,6,0,7,8,9,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21860 : Forces 14 118 10 [1,0,6,0,7,8,0,9,0,4,0,3,2] [] Required := by
  refine priced 9998 [(170,p 0x6cd5a8d9a941528e61472911c831a3082),(455,p 0x6cd5a8d96941524e610728f1883162882),(57,p 0x6cd5a8a94941120e610728d1483122082),(511,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21861 : Forces 14 118 10 [1,0,6,0,7,8,0,0,9,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad25d524e610728f1883162882),(217,p 0xd5ac9a239cc10840e1882)] ?_
  decide +kernel

theorem step21862 : Forces 14 118 10 [1,0,6,0,7,8,0,0,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b5d524e610728f1883162882),(2,p 0x1555320e60e728d1083122082),(2,p 0x269a239cc10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11751 : Forces 14 118 9 [1,0,6,0,7,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21857⟩, True.intro⟩, step21858⟩, True.intro⟩, True.intro⟩, step21859⟩, step21860⟩, step21861⟩, True.intro⟩, step21862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21863 : Forces 14 118 10 [1,0,6,0,7,0,8,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78876 : Forces 14 118 12 [1,9,6,0,7,0,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78877 : Forces 14 118 12 [1,9,6,11,7,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step127192 : Forces 14 118 13 [1,9,6,0,7,11,8,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step127193 : Forces 14 118 13 [1,9,6,12,7,11,8,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step157965 : Forces 14 118 14 [1,9,6,0,7,11,8,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157966 : Forces 14 118 14 [1,9,6,13,7,11,8,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step157967 : Forces 14 118 14 [1,9,6,0,7,11,8,12,13,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x1b356a1ab48b5a078c41852082902),(172,p 0xd9ab50d5a468a41842082102)] ?_
  decide +kernel

theorem step157968 : Forces 14 118 14 [1,9,6,0,7,11,8,12,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127194 : Forces 14 118 13 [1,9,6,0,7,11,8,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157967⟩, True.intro⟩, step157968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127195 : Forces 14 118 13 [1,9,6,0,7,11,8,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127196 : Forces 14 118 13 [1,9,6,0,7,11,8,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78878 : Forces 14 118 12 [1,9,6,0,7,11,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127194⟩, step127195⟩, True.intro⟩, step127196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127197 : Forces 14 118 13 [1,9,6,0,7,0,8,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127198 : Forces 14 118 13 [1,9,6,12,7,0,8,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step127199 : Forces 14 118 13 [1,9,6,0,7,12,8,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step127200 : Forces 14 118 13 [1,9,6,0,7,0,8,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127201 : Forces 14 118 13 [1,9,6,0,7,0,8,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78879 : Forces 14 118 12 [1,9,6,0,7,0,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127198⟩, True.intro⟩, step127199⟩, True.intro⟩, True.intro⟩, step127200⟩, True.intro⟩, step127201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78880 : Forces 14 118 12 [1,9,6,0,7,0,8,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78881 : Forces 14 118 12 [1,9,6,0,7,0,8,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40961 : Forces 14 118 11 [1,9,6,0,7,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78877⟩, True.intro⟩, step78878⟩, True.intro⟩, step78879⟩, step78880⟩, True.intro⟩, step78881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21864 : Forces 14 118 10 [1,9,6,0,7,0,8,0,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40961
  decide +kernel

theorem step21865 : Forces 14 118 10 [1,0,6,9,7,0,8,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21866 : Forces 14 118 10 [1,0,6,0,7,9,8,0,0,4,0,3,2] [] Required := by
  refine priced 9999 [(104,p 0x6cd5a8db6520e29061482911c831a3082),(625,p 0x6cd5a8daa520e250610828f1883162882),(521,p 0x366ad4555210710830b10830e1882),(104,p 0x21080a1082)] ?_
  decide +kernel

theorem step21867 : Forces 14 118 10 [1,0,6,0,7,0,8,9,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step21868 : Forces 14 118 10 [1,0,6,0,7,0,8,0,9,4,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21869 : Forces 14 118 10 [1,0,6,0,7,0,8,0,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b5ca41c990628f1883162882),(2,p 0x1554941c88e628d1083122082),(2,p 0x4d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11752 : Forces 14 118 9 [1,0,6,0,7,0,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21864⟩, True.intro⟩, step21865⟩, True.intro⟩, step21866⟩, True.intro⟩, step21867⟩, step21868⟩, True.intro⟩, step21869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21870 : Forces 14 118 10 [1,0,6,0,7,0,0,8,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step78882 : Forces 14 118 12 [1,9,6,0,7,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78883 : Forces 14 118 12 [1,9,6,11,7,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step127202 : Forces 14 118 13 [1,9,6,0,7,11,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127203 : Forces 14 118 13 [1,9,6,12,7,11,0,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step157969 : Forces 14 118 14 [1,9,6,0,7,11,12,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157970 : Forces 14 118 14 [1,9,6,13,7,11,12,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step157971 : Forces 14 118 14 [1,9,6,0,7,11,12,8,13,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x1b356a1ab48b5a078c41852082902),(172,p 0xd9ab50d5a468a41842082102)] ?_
  decide +kernel

theorem step157972 : Forces 14 118 14 [1,9,6,0,7,11,12,8,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127204 : Forces 14 118 13 [1,9,6,0,7,11,12,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157971⟩, True.intro⟩, step157972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127205 : Forces 14 118 13 [1,9,6,0,7,11,0,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127206 : Forces 14 118 13 [1,9,6,0,7,11,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78884 : Forces 14 118 12 [1,9,6,0,7,11,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127203⟩, True.intro⟩, True.intro⟩, step127204⟩, True.intro⟩, step127205⟩, True.intro⟩, step127206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127207 : Forces 14 118 13 [1,9,6,0,7,0,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127208 : Forces 14 118 13 [1,9,6,12,7,0,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step127209 : Forces 14 118 13 [1,9,6,0,7,12,11,8,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step127210 : Forces 14 118 13 [1,9,6,0,7,0,11,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127211 : Forces 14 118 13 [1,9,6,0,7,0,11,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78885 : Forces 14 118 12 [1,9,6,0,7,0,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127208⟩, True.intro⟩, step127209⟩, True.intro⟩, True.intro⟩, step127210⟩, True.intro⟩, step127211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78886 : Forces 14 118 12 [1,9,6,0,7,0,0,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78887 : Forces 14 118 12 [1,9,6,0,7,0,0,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40962 : Forces 14 118 11 [1,9,6,0,7,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78883⟩, True.intro⟩, step78884⟩, step78885⟩, True.intro⟩, step78886⟩, True.intro⟩, step78887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21871 : Forces 14 118 10 [1,9,6,0,7,0,0,8,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step40962
  decide +kernel

theorem step21872 : Forces 14 118 10 [1,0,6,9,7,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21873 : Forces 14 118 10 [1,0,6,0,7,9,0,8,0,4,0,3,2] [] Required := by
  refine priced 9998 [(170,p 0x6cd5a8d9a941528e61472911c831a3082),(455,p 0x6cd5a8d96941524e610728f1883162882),(57,p 0x6cd5a8a94941120e610728d1483122082),(511,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21874 : Forces 14 118 10 [1,0,6,0,7,0,9,8,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step21875 : Forces 14 118 10 [1,0,6,0,7,0,0,8,9,4,0,3,2] [] Required := by
  refine priced 21 [(1,p 0x6cd5a86ad231682aa92628f1883162882),(1,p 0x6cd5a86ad22d682a990628d1883162882)] ?_
  decide +kernel

theorem step21876 : Forces 14 118 10 [1,0,6,0,7,0,0,8,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f1883162882),(2,p 0x1529282688e628d1083122082),(2,p 0x4c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11753 : Forces 14 118 9 [1,0,6,0,7,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21871⟩, True.intro⟩, step21872⟩, True.intro⟩, step21873⟩, step21874⟩, True.intro⟩, step21875⟩, True.intro⟩, step21876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11754 : Forces 14 118 9 [1,0,6,0,7,0,0,0,8,4,0,3,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab50d5a4daaa92628d1883162882),(821,p 0xd9ab50d5a4aaa990628d1883162882),(75,p 0xd9ab50d5a4aa678e628b14830e1882),(74,p 0x18b5933cd18c50e1882),(523,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step11755 : Forces 14 118 9 [1,0,6,0,7,0,0,0,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f1883162882),(2,p 0x2aaa688e628d1083122082),(2,p 0x9a689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4951 : Forces 14 118 8 [1,0,6,0,7,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11749⟩, True.intro⟩, step11750⟩, True.intro⟩, step11751⟩, step11752⟩, step11753⟩, step11754⟩, True.intro⟩, step11755⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
