import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30212 : Forces 14 118 11 [1,3,0,0,7,0,9,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55683 : Forces 14 118 12 [1,3,10,0,7,0,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step55684 : Forces 14 118 12 [1,3,10,11,7,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step95991 : Forces 14 118 13 [1,3,10,0,7,11,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step95992 : Forces 14 118 13 [1,3,10,12,7,11,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step174913 : Forces 14 118 16 [1,3,10,0,7,11,9,12,5,0,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step174914 : Forces 14 118 16 [1,3,10,15,7,11,9,12,5,0,0,6,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step174915 : Forces 14 118 16 [1,3,10,0,7,11,9,12,5,15,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174916 : Forces 14 118 16 [1,3,10,0,7,11,9,12,5,0,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step163958 : Forces 14 118 15 [1,3,10,0,7,11,9,12,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step174913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174915⟩, step174916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137943 : Forces 14 118 14 [1,3,10,0,7,11,9,12,5,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163958
  decide +kernel

theorem step95993 : Forces 14 118 13 [1,3,10,0,7,11,9,12,5,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137943
  decide +kernel

theorem step174917 : Forces 14 118 16 [1,3,10,0,7,11,9,0,5,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174918 : Forces 14 118 16 [1,3,10,15,7,11,9,0,5,12,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c)] ?_
  decide +kernel

theorem step174919 : Forces 14 118 16 [1,3,10,0,7,11,9,15,5,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step174920 : Forces 14 118 16 [1,3,10,0,7,11,9,0,5,12,15,6,2] [] Required := by
  refine collision 4 7 9 11 27 ?_
  decide +kernel

theorem step163959 : Forces 14 118 15 [1,3,10,0,7,11,9,0,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step174917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174919⟩, True.intro⟩, True.intro⟩, step174920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137944 : Forces 14 118 14 [1,3,10,0,7,11,9,0,5,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163959
  decide +kernel

theorem step95994 : Forces 14 118 13 [1,3,10,0,7,11,9,0,5,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137944
  decide +kernel

theorem step95995 : Forces 14 118 13 [1,3,10,0,7,11,9,0,5,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step55685 : Forces 14 118 12 [1,3,10,0,7,11,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95993⟩, True.intro⟩, step95994⟩, step95995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95996 : Forces 14 118 13 [1,3,10,0,7,0,9,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step95997 : Forces 14 118 13 [1,3,10,12,7,0,9,11,5,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step174921 : Forces 14 118 16 [1,3,10,0,7,12,9,11,5,0,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step174922 : Forces 14 118 16 [1,3,10,15,7,12,9,11,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step174923 : Forces 14 118 16 [1,3,10,0,7,12,9,11,5,15,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step174924 : Forces 14 118 16 [1,3,10,0,7,12,9,11,5,0,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step163960 : Forces 14 118 15 [1,3,10,0,7,12,9,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step174921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174923⟩, step174924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137945 : Forces 14 118 14 [1,3,10,0,7,12,9,11,5,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163960
  decide +kernel

theorem step95998 : Forces 14 118 13 [1,3,10,0,7,12,9,11,5,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137945
  decide +kernel

theorem step95999 : Forces 14 118 13 [1,3,10,0,7,0,9,11,5,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step96000 : Forces 14 118 13 [1,3,10,0,7,0,9,11,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55686 : Forces 14 118 12 [1,3,10,0,7,0,9,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95997⟩, True.intro⟩, step95998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95999⟩, step96000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96001 : Forces 14 118 13 [1,3,10,0,7,0,9,0,5,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step96002 : Forces 14 118 13 [1,3,10,12,7,0,9,0,5,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step174925 : Forces 14 118 16 [1,3,10,0,7,12,9,0,5,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174926 : Forces 14 118 16 [1,3,10,15,7,12,9,0,5,11,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step185219 : Forces 14 118 18 [1,3,10,0,7,12,9,15,5,11,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185220 : Forces 14 118 18 [1,3,10,17,7,12,9,15,5,11,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step185221 : Forces 14 118 18 [1,3,10,0,7,12,9,15,5,11,17,6,2] [] Required := by
  refine collision 5 8 9 13 36 ?_
  decide +kernel

theorem step181562 : Forces 14 118 17 [1,3,10,0,7,12,9,15,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step185219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174927 : Forces 14 118 16 [1,3,10,0,7,12,9,15,5,11,0,6,2] [] Required := by
  refine advance 8 10 ?_ step181562
  decide +kernel

theorem step174928 : Forces 14 118 16 [1,3,10,0,7,12,9,0,5,11,15,6,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step163961 : Forces 14 118 15 [1,3,10,0,7,12,9,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step174925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174927⟩, True.intro⟩, True.intro⟩, step174928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137946 : Forces 14 118 14 [1,3,10,0,7,12,9,0,5,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step163961
  decide +kernel

theorem step96003 : Forces 14 118 13 [1,3,10,0,7,12,9,0,5,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step137946
  decide +kernel

theorem step96004 : Forces 14 118 13 [1,3,10,0,7,0,9,12,5,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5863182108)] ?_
  decide +kernel

theorem step96005 : Forces 14 118 13 [1,3,10,0,7,0,9,0,5,11,12,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step55687 : Forces 14 118 12 [1,3,10,0,7,0,9,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step96001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96002⟩, True.intro⟩, step96003⟩, True.intro⟩, step96004⟩, True.intro⟩, True.intro⟩, step96005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96006 : Forces 14 118 13 [1,3,10,0,7,0,9,0,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step96007 : Forces 14 118 13 [1,3,10,12,7,0,9,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step96008 : Forces 14 118 13 [1,3,10,0,7,12,9,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step96009 : Forces 14 118 13 [1,3,10,0,7,0,9,12,5,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step96010 : Forces 14 118 13 [1,3,10,0,7,0,9,0,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55688 : Forces 14 118 12 [1,3,10,0,7,0,9,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step96006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96007⟩, True.intro⟩, step96008⟩, True.intro⟩, step96009⟩, True.intro⟩, step96010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30213 : Forces 14 118 11 [1,3,10,0,7,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step55684⟩, True.intro⟩, step55685⟩, True.intro⟩, step55686⟩, True.intro⟩, step55687⟩, step55688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55689 : Forces 14 118 12 [1,3,0,10,7,0,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55690 : Forces 14 118 12 [1,3,11,10,7,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step55691 : Forces 14 118 12 [1,3,0,10,7,11,9,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step96011 : Forces 14 118 13 [1,3,0,10,7,0,9,11,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step96012 : Forces 14 118 13 [1,3,12,10,7,0,9,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step96013 : Forces 14 118 13 [1,3,0,10,7,12,9,11,5,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step96014 : Forces 14 118 13 [1,3,0,10,7,0,9,11,5,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step96015 : Forces 14 118 13 [1,3,0,10,7,0,9,11,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55692 : Forces 14 118 12 [1,3,0,10,7,0,9,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96012⟩, True.intro⟩, True.intro⟩, step96013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96014⟩, step96015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55693 : Forces 14 118 12 [1,3,0,10,7,0,9,0,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step55694 : Forces 14 118 12 [1,3,0,10,7,0,9,0,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step30214 : Forces 14 118 11 [1,3,0,10,7,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55690⟩, True.intro⟩, True.intro⟩, step55691⟩, True.intro⟩, step55692⟩, True.intro⟩, step55693⟩, step55694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55695 : Forces 14 118 12 [1,3,0,0,7,10,9,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step96016 : Forces 14 118 13 [1,3,11,0,7,10,9,0,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step96017 : Forces 14 118 13 [1,3,11,12,7,10,9,0,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step96018 : Forces 14 118 13 [1,3,11,0,7,10,9,12,5,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step96019 : Forces 14 118 13 [1,3,11,0,7,10,9,0,5,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step137947 : Forces 14 118 14 [1,3,11,0,7,10,9,0,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step137948 : Forces 14 118 14 [1,3,11,13,7,10,9,0,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step137949 : Forces 14 118 14 [1,3,11,0,7,10,9,13,5,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step137950 : Forces 14 118 14 [1,3,11,0,7,10,9,0,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step96020 : Forces 14 118 13 [1,3,11,0,7,10,9,0,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step137947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137949⟩, True.intro⟩, step137950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55696 : Forces 14 118 12 [1,3,11,0,7,10,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96018⟩, True.intro⟩, step96019⟩, step96020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55697 : Forces 14 118 12 [1,3,0,11,7,10,9,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step55698 : Forces 14 118 12 [1,3,0,0,7,10,9,11,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step96021 : Forces 14 118 13 [1,3,0,0,7,10,9,0,5,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96022 : Forces 14 118 13 [1,3,12,0,7,10,9,0,5,11,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step96023 : Forces 14 118 13 [1,3,0,12,7,10,9,0,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step96024 : Forces 14 118 13 [1,3,0,0,7,10,9,12,5,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step137951 : Forces 14 118 14 [1,3,0,0,7,10,9,0,5,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step137952 : Forces 14 118 14 [1,3,13,0,7,10,9,0,5,11,12,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step137953 : Forces 14 118 14 [1,3,0,13,7,10,9,0,5,11,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step137954 : Forces 14 118 14 [1,3,0,0,7,10,9,13,5,11,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step96025 : Forces 14 118 13 [1,3,0,0,7,10,9,0,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step137951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137952⟩, step137953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55699 : Forces 14 118 12 [1,3,0,0,7,10,9,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step96021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96022⟩, step96023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96024⟩, True.intro⟩, True.intro⟩, step96025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55700 : Forces 14 118 12 [1,3,0,0,7,10,9,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step30215 : Forces 14 118 11 [1,3,0,0,7,10,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55696⟩, step55697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55698⟩, True.intro⟩, step55699⟩, step55700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55701 : Forces 14 118 12 [1,3,0,0,7,0,9,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step55702 : Forces 14 118 12 [1,3,11,0,7,0,9,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step96026 : Forces 14 118 13 [1,3,0,11,7,0,9,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step96027 : Forces 14 118 13 [1,3,12,11,7,0,9,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step96028 : Forces 14 118 13 [1,3,0,11,7,12,9,10,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step96029 : Forces 14 118 13 [1,3,0,11,7,0,9,10,5,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step96030 : Forces 14 118 13 [1,3,0,11,7,0,9,10,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step55703 : Forces 14 118 12 [1,3,0,11,7,0,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96027⟩, True.intro⟩, True.intro⟩, step96028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96029⟩, step96030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55704 : Forces 14 118 12 [1,3,0,0,7,11,9,10,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step55705 : Forces 14 118 12 [1,3,0,0,7,0,9,10,5,11,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48b5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0a92628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2),(1,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step55706 : Forces 14 118 12 [1,3,0,0,7,0,9,10,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30216 : Forces 14 118 11 [1,3,0,0,7,0,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55702⟩, step55703⟩, True.intro⟩, step55704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55705⟩, step55706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55707 : Forces 14 118 12 [1,3,0,0,7,0,9,0,5,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55708 : Forces 14 118 12 [1,3,11,0,7,0,9,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step55709 : Forces 14 118 12 [1,3,0,11,7,0,9,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step96031 : Forces 14 118 13 [1,3,0,0,7,11,9,0,5,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step96032 : Forces 14 118 13 [1,3,12,0,7,11,9,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step96033 : Forces 14 118 13 [1,3,0,12,7,11,9,0,5,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96034 : Forces 14 118 13 [1,3,0,0,7,11,9,12,5,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step96035 : Forces 14 118 13 [1,3,0,0,7,11,9,0,5,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step55710 : Forces 14 118 12 [1,3,0,0,7,11,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step96031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96032⟩, step96033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96034⟩, True.intro⟩, True.intro⟩, step96035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55711 : Forces 14 118 12 [1,3,0,0,7,0,9,11,5,10,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step55712 : Forces 14 118 12 [1,3,0,0,7,0,9,0,5,10,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c88e628d24418820c2)] ?_
  decide +kernel

theorem step30217 : Forces 14 118 11 [1,3,0,0,7,0,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step55707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55708⟩, step55709⟩, True.intro⟩, step55710⟩, True.intro⟩, step55711⟩, True.intro⟩, True.intro⟩, step55712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55713 : Forces 14 118 12 [1,3,0,0,7,0,9,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step96036 : Forces 14 118 13 [1,3,11,0,7,0,9,0,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step96037 : Forces 14 118 13 [1,3,11,12,7,0,9,0,5,0,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step137955 : Forces 14 118 14 [1,3,11,0,7,12,9,0,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step137956 : Forces 14 118 14 [1,3,11,13,7,12,9,0,5,0,10,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step137957 : Forces 14 118 14 [1,3,11,0,7,12,9,13,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step137958 : Forces 14 118 14 [1,3,11,0,7,12,9,0,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96038 : Forces 14 118 13 [1,3,11,0,7,12,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137957⟩, True.intro⟩, step137958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96039 : Forces 14 118 13 [1,3,11,0,7,0,9,12,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step96040 : Forces 14 118 13 [1,3,11,0,7,0,9,0,5,12,10,6,2] [] Required := by
  refine priced 10003 [(426,p 0x2a520e44731468a41852082902),(851,p 0x2a520e44731458a41842082102),(1063,p 0x42103c63142108)] ?_
  decide +kernel

theorem step55714 : Forces 14 118 12 [1,3,11,0,7,0,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step96036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step96037⟩, True.intro⟩, step96038⟩, True.intro⟩, step96039⟩, True.intro⟩, step96040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55715 : Forces 14 118 12 [1,3,0,11,7,0,9,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step55716 : Forces 14 118 12 [1,3,0,0,7,11,9,0,5,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step55717 : Forces 14 118 12 [1,3,0,0,7,0,9,11,5,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step55718 : Forces 14 118 12 [1,3,0,0,7,0,9,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30218 : Forces 14 118 11 [1,3,0,0,7,0,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55714⟩, step55715⟩, True.intro⟩, step55716⟩, True.intro⟩, step55717⟩, True.intro⟩, step55718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16395 : Forces 14 118 10 [1,3,0,0,7,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30213⟩, step30214⟩, True.intro⟩, step30215⟩, True.intro⟩, step30216⟩, True.intro⟩, step30217⟩, step30218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30219 : Forces 14 118 11 [1,3,0,0,7,0,0,9,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step30220 : Forces 14 118 11 [1,3,10,0,7,0,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step55719 : Forces 14 118 12 [1,3,0,10,7,0,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step55720 : Forces 14 118 12 [1,3,11,10,7,0,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55721 : Forces 14 118 12 [1,3,0,10,7,11,0,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step96041 : Forces 14 118 13 [1,3,0,10,7,0,11,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step96042 : Forces 14 118 13 [1,3,12,10,7,0,11,9,5,0,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step96043 : Forces 14 118 13 [1,3,0,10,7,12,11,9,5,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step96044 : Forces 14 118 13 [1,3,0,10,7,0,11,9,5,12,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step96045 : Forces 14 118 13 [1,3,0,10,7,0,11,9,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55722 : Forces 14 118 12 [1,3,0,10,7,0,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96042⟩, True.intro⟩, True.intro⟩, step96043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96044⟩, step96045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55723 : Forces 14 118 12 [1,3,0,10,7,0,0,9,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step55724 : Forces 14 118 12 [1,3,0,10,7,0,0,9,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step30221 : Forces 14 118 11 [1,3,0,10,7,0,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55720⟩, True.intro⟩, True.intro⟩, step55721⟩, step55722⟩, True.intro⟩, True.intro⟩, step55723⟩, step55724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55725 : Forces 14 118 12 [1,3,0,0,7,10,0,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step55726 : Forces 14 118 12 [1,3,11,0,7,10,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55727 : Forces 14 118 12 [1,3,0,11,7,10,0,9,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step96046 : Forces 14 118 13 [1,3,0,0,7,10,11,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step96047 : Forces 14 118 13 [1,3,12,0,7,10,11,9,5,0,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0xdb66a92314814a38a51878c41862083102),(1177,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step96048 : Forces 14 118 13 [1,3,0,12,7,10,11,9,5,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520528e34618830c2),(416,p 0x36d9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step96049 : Forces 14 118 13 [1,3,0,0,7,10,11,9,5,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step96050 : Forces 14 118 13 [1,3,0,0,7,10,11,9,5,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step55728 : Forces 14 118 12 [1,3,0,0,7,10,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96047⟩, step96048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96049⟩, step96050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55729 : Forces 14 118 12 [1,3,0,0,7,10,0,9,5,11,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step55730 : Forces 14 118 12 [1,3,0,0,7,10,0,9,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30222 : Forces 14 118 11 [1,3,0,0,7,10,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55726⟩, step55727⟩, True.intro⟩, True.intro⟩, step55728⟩, True.intro⟩, True.intro⟩, step55729⟩, step55730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55731 : Forces 14 118 12 [1,3,0,0,7,0,10,9,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step55732 : Forces 14 118 12 [1,3,11,0,7,0,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step96051 : Forces 14 118 13 [1,3,0,11,7,0,10,9,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step96052 : Forces 14 118 13 [1,3,12,11,7,0,10,9,5,0,0,6,2] [] Required := by
  refine priced 10002 [(1250,p 0x1b6cb52452904473143188),(417,p 0x1b54a52452904473143188)] ?_
  decide +kernel

theorem step96053 : Forces 14 118 13 [1,3,0,11,7,12,10,9,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step96054 : Forces 14 118 13 [1,3,0,11,7,0,10,9,5,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step96055 : Forces 14 118 13 [1,3,0,11,7,0,10,9,5,0,12,6,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step55733 : Forces 14 118 12 [1,3,0,11,7,0,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96052⟩, True.intro⟩, True.intro⟩, step96053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96054⟩, step96055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55734 : Forces 14 118 12 [1,3,0,0,7,11,10,9,5,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step55735 : Forces 14 118 12 [1,3,0,0,7,0,10,9,5,11,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step55736 : Forces 14 118 12 [1,3,0,0,7,0,10,9,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30223 : Forces 14 118 11 [1,3,0,0,7,0,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55732⟩, step55733⟩, True.intro⟩, step55734⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55735⟩, step55736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30224 : Forces 14 118 11 [1,3,0,0,7,0,0,9,5,10,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step55737 : Forces 14 118 12 [1,3,0,0,7,0,0,9,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step55738 : Forces 14 118 12 [1,3,11,0,7,0,0,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step55739 : Forces 14 118 12 [1,3,0,11,7,0,0,9,5,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step55740 : Forces 14 118 12 [1,3,0,0,7,11,0,9,5,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step96056 : Forces 14 118 13 [1,3,0,0,7,0,11,9,5,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step96057 : Forces 14 118 13 [1,3,12,0,7,0,11,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step137959 : Forces 14 118 14 [1,3,0,12,7,0,11,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137960 : Forces 14 118 14 [1,3,13,12,7,0,11,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137961 : Forces 14 118 14 [1,3,0,12,7,13,11,9,5,0,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step137962 : Forces 14 118 14 [1,3,0,12,7,0,11,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96058 : Forces 14 118 13 [1,3,0,12,7,0,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137960⟩, True.intro⟩, True.intro⟩, step137961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137963 : Forces 14 118 14 [1,3,0,0,7,12,11,9,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step137964 : Forces 14 118 14 [1,3,13,0,7,12,11,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137965 : Forces 14 118 14 [1,3,0,13,7,12,11,9,5,0,10,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step137966 : Forces 14 118 14 [1,3,0,0,7,12,11,9,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96059 : Forces 14 118 13 [1,3,0,0,7,12,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step137963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137964⟩, step137965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96060 : Forces 14 118 13 [1,3,0,0,7,0,11,9,5,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step55741 : Forces 14 118 12 [1,3,0,0,7,0,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step96056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96057⟩, step96058⟩, True.intro⟩, step96059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55742 : Forces 14 118 12 [1,3,0,0,7,0,0,9,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30225 : Forces 14 118 11 [1,3,0,0,7,0,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step55737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55738⟩, step55739⟩, True.intro⟩, step55740⟩, step55741⟩, True.intro⟩, True.intro⟩, step55742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16396 : Forces 14 118 10 [1,3,0,0,7,0,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30220⟩, step30221⟩, True.intro⟩, step30222⟩, step30223⟩, True.intro⟩, True.intro⟩, step30224⟩, step30225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30226 : Forces 14 118 11 [1,3,0,0,7,0,0,0,5,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa990628f34518828c2),(2,p 0x6cd5a8aa688e628d24418820c2),(2,p 0xd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step30227 : Forces 14 118 11 [1,3,10,0,7,0,0,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step30228 : Forces 14 118 11 [1,3,0,10,7,0,0,0,5,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step55743 : Forces 14 118 12 [1,3,0,0,7,10,0,0,5,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step55744 : Forces 14 118 12 [1,3,11,0,7,10,0,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step55745 : Forces 14 118 12 [1,3,0,11,7,10,0,0,5,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step96061 : Forces 14 118 13 [1,3,0,0,7,10,11,0,5,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step137967 : Forces 14 118 14 [1,3,12,0,7,10,11,0,5,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step137968 : Forces 14 118 14 [1,3,12,13,7,10,11,0,5,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step137969 : Forces 14 118 14 [1,3,12,0,7,10,11,13,5,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step137970 : Forces 14 118 14 [1,3,12,0,7,10,11,0,5,9,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step96062 : Forces 14 118 13 [1,3,12,0,7,10,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step137967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137969⟩, True.intro⟩, True.intro⟩, step137970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96063 : Forces 14 118 13 [1,3,0,12,7,10,11,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96064 : Forces 14 118 13 [1,3,0,0,7,10,11,12,5,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step96065 : Forces 14 118 13 [1,3,0,0,7,10,11,0,5,9,12,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step55746 : Forces 14 118 12 [1,3,0,0,7,10,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step96061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96062⟩, step96063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96064⟩, True.intro⟩, True.intro⟩, step96065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55747 : Forces 14 118 12 [1,3,0,0,7,10,0,11,5,9,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step55748 : Forces 14 118 12 [1,3,0,0,7,10,0,0,5,9,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30229 : Forces 14 118 11 [1,3,0,0,7,10,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step55743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55744⟩, step55745⟩, True.intro⟩, True.intro⟩, step55746⟩, step55747⟩, True.intro⟩, True.intro⟩, step55748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55749 : Forces 14 118 12 [1,3,0,0,7,0,10,0,5,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55750 : Forces 14 118 12 [1,3,11,0,7,0,10,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step55751 : Forces 14 118 12 [1,3,0,11,7,0,10,0,5,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step96066 : Forces 14 118 13 [1,3,0,0,7,11,10,0,5,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step137971 : Forces 14 118 14 [1,3,12,0,7,11,10,0,5,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step137972 : Forces 14 118 14 [1,3,12,13,7,11,10,0,5,9,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step137973 : Forces 14 118 14 [1,3,12,0,7,11,10,13,5,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step137974 : Forces 14 118 14 [1,3,12,0,7,11,10,0,5,9,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step96067 : Forces 14 118 13 [1,3,12,0,7,11,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step137971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step137972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137973⟩, True.intro⟩, True.intro⟩, step137974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96068 : Forces 14 118 13 [1,3,0,12,7,11,10,0,5,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step96069 : Forces 14 118 13 [1,3,0,0,7,11,10,12,5,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b40f2c518828c2)] ?_
  decide +kernel

theorem step96070 : Forces 14 118 13 [1,3,0,0,7,11,10,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step55752 : Forces 14 118 12 [1,3,0,0,7,11,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step96066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96067⟩, step96068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96069⟩, True.intro⟩, True.intro⟩, step96070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55753 : Forces 14 118 12 [1,3,0,0,7,0,10,11,5,9,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step55754 : Forces 14 118 12 [1,3,0,0,7,0,10,0,5,9,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30230 : Forces 14 118 11 [1,3,0,0,7,0,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step55749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55750⟩, step55751⟩, True.intro⟩, step55752⟩, True.intro⟩, step55753⟩, True.intro⟩, True.intro⟩, step55754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30231 : Forces 14 118 11 [1,3,0,0,7,0,0,10,5,9,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step30232 : Forces 14 118 11 [1,3,0,0,7,0,0,0,5,9,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step16397 : Forces 14 118 10 [1,3,0,0,7,0,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step30226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30227⟩, step30228⟩, True.intro⟩, step30229⟩, step30230⟩, step30231⟩, True.intro⟩, True.intro⟩, step30232⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
