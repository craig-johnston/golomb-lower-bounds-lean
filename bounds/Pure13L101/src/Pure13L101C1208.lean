import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36830 : Forces 13 101 9 [1,4,0,0,7,3,0,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step77751 : Forces 13 101 10 [1,4,8,0,7,3,0,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step77752 : Forces 13 101 10 [1,4,8,9,7,3,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step77753 : Forces 13 101 10 [1,4,8,0,7,3,9,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step214886 : Forces 13 101 12 [1,4,8,0,7,3,0,9,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step214887 : Forces 13 101 12 [1,4,8,11,7,3,0,9,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step214888 : Forces 13 101 12 [1,4,8,0,7,3,11,9,0,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a326250292712930949478c41862083102),(769,p 0xc5ac4a52),(2308,p 0x5ad6)] ?_
  decide +kernel

theorem step214889 : Forces 13 101 12 [1,4,8,0,7,3,0,9,11,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a92730939478c41862083102),(1539,p 0xc5ac39ce),(384,p 0x62d6)] ?_
  decide +kernel

theorem step214890 : Forces 13 101 12 [1,4,8,0,7,3,0,9,0,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step138004 : Forces 13 101 11 [1,4,8,0,7,3,0,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step214886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214887⟩, True.intro⟩, True.intro⟩, step214888⟩, True.intro⟩, step214889⟩, True.intro⟩, step214890⟩, True.intro⟩
  decide +kernel

theorem step77754 : Forces 13 101 10 [1,4,8,0,7,3,0,9,0,6,0,2] [] Required := by
  refine advance 4 6 ?_ step138004
  decide +kernel

theorem step77755 : Forces 13 101 10 [1,4,8,0,7,3,0,0,9,6,0,2] [] Required := by
  refine priced 9998 [(143,p 0x3262d4316932a94730939478e41862083102),(571,p 0x3262d4316932a92730839478c41862083102),(286,p 0x19316a2278e73073942908),(1571,p 0x316b2239ce)] ?_
  decide +kernel

theorem step77756 : Forces 13 101 10 [1,4,8,0,7,3,0,0,0,6,9,2] [] Required := by
  refine priced 9999 [(769,p 0xcaa990730839478c41862083102),(3846,p 0x9a239ce),(770,p 0x264210)] ?_
  decide +kernel

theorem step36831 : Forces 13 101 9 [1,4,8,0,7,3,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step77751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77752⟩, True.intro⟩, True.intro⟩, step77753⟩, step77754⟩, step77755⟩, True.intro⟩, step77756⟩, True.intro⟩
  decide +kernel

theorem step36832 : Forces 13 101 9 [1,4,0,8,7,3,0,0,0,6,0,2] [] Required := by
  refine priced 10005 [(202,p 0x64c5a8cb2a94730939441c834618830c2),(556,p 0x64c5a8cb2992730839441c834618830c2),(909,p 0x3262d45513c739818c6),(151,p 0xc5ac4210)] ?_
  decide +kernel

theorem step36833 : Forces 13 101 9 [1,4,0,0,7,3,8,0,0,6,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step77757 : Forces 13 101 10 [1,4,0,0,7,3,0,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step214891 : Forces 13 101 12 [1,4,9,0,7,3,0,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step214892 : Forces 13 101 12 [1,4,9,11,7,3,0,8,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step214893 : Forces 13 101 12 [1,4,9,0,7,3,11,8,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step214894 : Forces 13 101 12 [1,4,9,0,7,3,0,8,11,6,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0x3262d43c73982108),(714,p 0x62d6)] ?_
  decide +kernel

theorem step214895 : Forces 13 101 12 [1,4,9,0,7,3,0,8,0,6,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step138005 : Forces 13 101 11 [1,4,9,0,7,3,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step214891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214892⟩, True.intro⟩, True.intro⟩, step214893⟩, True.intro⟩, step214894⟩, True.intro⟩, step214895⟩, True.intro⟩
  decide +kernel

theorem step77758 : Forces 13 101 10 [1,4,9,0,7,3,0,8,0,6,0,2] [] Required := by
  refine advance 4 6 ?_ step138005
  decide +kernel

theorem step77759 : Forces 13 101 10 [1,4,0,9,7,3,0,8,0,6,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step77760 : Forces 13 101 10 [1,4,0,0,7,3,9,8,0,6,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step214896 : Forces 13 101 12 [1,4,0,0,7,3,0,8,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step214897 : Forces 13 101 12 [1,4,11,0,7,3,0,8,9,6,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step214898 : Forces 13 101 12 [1,4,0,11,7,3,0,8,9,6,0,2] [] Required := by
  refine priced 9999 [(667,p 0x19316a18b48c5a0a94730939441c834618830c2),(166,p 0x19316a18b48c5a0990730839439c834618830c2)] ?_
  decide +kernel

theorem step214899 : Forces 13 101 12 [1,4,0,0,7,3,11,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step214900 : Forces 13 101 12 [1,4,0,0,7,3,0,8,9,6,11,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step138006 : Forces 13 101 11 [1,4,0,0,7,3,0,8,9,6,0,2] [] Required := by
  refine splitGap ?_ step214896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214897⟩, step214898⟩, True.intro⟩, True.intro⟩, step214899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214900⟩, True.intro⟩
  decide +kernel

theorem step77761 : Forces 13 101 10 [1,4,0,0,7,3,0,8,9,6,0,2] [] Required := by
  refine advance 4 6 ?_ step138006
  decide +kernel

theorem step307558 : Forces 13 101 13 [1,4,0,0,7,3,0,8,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307559 : Forces 13 101 13 [1,4,12,0,7,3,0,8,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step379960 : Forces 13 101 14 [1,4,0,12,7,3,0,8,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step379961 : Forces 13 101 14 [1,4,13,12,7,3,0,8,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379962 : Forces 13 101 14 [1,4,0,12,7,3,13,8,0,6,9,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step379963 : Forces 13 101 14 [1,4,0,12,7,3,0,8,13,6,9,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step307560 : Forces 13 101 13 [1,4,0,12,7,3,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step379960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379962⟩, True.intro⟩, step379963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307561 : Forces 13 101 13 [1,4,0,0,7,3,12,8,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step379964 : Forces 13 101 14 [1,4,0,0,7,3,0,8,12,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379965 : Forces 13 101 14 [1,4,13,0,7,3,0,8,12,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379966 : Forces 13 101 14 [1,4,0,13,7,3,0,8,12,6,9,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step379967 : Forces 13 101 14 [1,4,0,0,7,3,13,8,12,6,9,2] [] Required := by
  refine priced 4 [(1,p 0xd24318818c2)] ?_
  decide +kernel

theorem step307562 : Forces 13 101 13 [1,4,0,0,7,3,0,8,12,6,9,2] [] Required := by
  refine splitGap ?_ step379964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379965⟩, step379966⟩, True.intro⟩, True.intro⟩, step379967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214901 : Forces 13 101 12 [1,4,0,0,7,3,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step307558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307559⟩, step307560⟩, True.intro⟩, True.intro⟩, step307561⟩, True.intro⟩, step307562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138007 : Forces 13 101 11 [1,4,0,0,7,3,0,8,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step214901
  decide +kernel

theorem step77762 : Forces 13 101 10 [1,4,0,0,7,3,0,8,0,6,9,2] [] Required := by
  refine advance 4 6 ?_ step138007
  decide +kernel

theorem step36834 : Forces 13 101 9 [1,4,0,0,7,3,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step77757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77758⟩, step77759⟩, True.intro⟩, True.intro⟩, step77760⟩, True.intro⟩, step77761⟩, True.intro⟩, step77762⟩, True.intro⟩
  decide +kernel

theorem step77763 : Forces 13 101 10 [1,4,0,0,7,3,0,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step77764 : Forces 13 101 10 [1,4,9,0,7,3,0,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step77765 : Forces 13 101 10 [1,4,0,9,7,3,0,0,8,6,0,2] [] Required := by
  refine priced 10002 [(294,p 0x3262d4316932a94730939441c834618830c2),(294,p 0x3262d4316932a94730939439c834618830c2),(294,p 0x19316a18b4953c739839ca24318818c2),(589,p 0x19316a18b4933c739839ca1c318818c2)] ?_
  decide +kernel

theorem step214902 : Forces 13 101 12 [1,4,0,0,7,3,9,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step214903 : Forces 13 101 12 [1,4,11,0,7,3,9,0,8,6,0,2] [] Required := by
  refine priced 9998 [(357,p 0x19316a18b499310718830a41498e41872083902),(2857,p 0x18b5884202108)] ?_
  decide +kernel

theorem step214904 : Forces 13 101 12 [1,4,0,11,7,3,9,0,8,6,0,2] [] Required := by
  refine priced 15 [(1,p 0x19316a18b499290714830a41442083c718838c2)] ?_
  decide +kernel

theorem step214905 : Forces 13 101 12 [1,4,0,0,7,3,9,11,8,6,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step214906 : Forces 13 101 12 [1,4,0,0,7,3,9,0,8,6,11,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step138008 : Forces 13 101 11 [1,4,0,0,7,3,9,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step214902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214903⟩, step214904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214905⟩, True.intro⟩, True.intro⟩, step214906⟩, True.intro⟩
  decide +kernel

theorem step77766 : Forces 13 101 10 [1,4,0,0,7,3,9,0,8,6,0,2] [] Required := by
  refine advance 4 6 ?_ step138008
  decide +kernel

theorem step77767 : Forces 13 101 10 [1,4,0,0,7,3,0,9,8,6,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step77768 : Forces 13 101 10 [1,4,0,0,7,3,0,0,8,6,9,2] [] Required := by
  refine priced 10 [(1,p 0x5511ce60e728d24318818c2),(1,p 0x4d11ce60e728d1c318818c2),(1,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step36835 : Forces 13 101 9 [1,4,0,0,7,3,0,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step77763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77764⟩, step77765⟩, True.intro⟩, True.intro⟩, step77766⟩, step77767⟩, True.intro⟩, True.intro⟩, step77768⟩, True.intro⟩
  decide +kernel

theorem step36836 : Forces 13 101 9 [1,4,0,0,7,3,0,0,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16463 : Forces 13 101 8 [1,4,0,0,7,3,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step36830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36831⟩, step36832⟩, True.intro⟩, True.intro⟩, step36833⟩, step36834⟩, step36835⟩, True.intro⟩, step36836⟩, True.intro⟩
  decide +kernel

theorem step36837 : Forces 13 101 9 [1,4,0,0,0,3,7,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step77769 : Forces 13 101 10 [1,4,8,0,0,3,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step77770 : Forces 13 101 10 [1,4,8,9,0,3,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4655290712831120a40e51872883942),(690,p 0x64c5a8ca64a0e21061e3148),(1207,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step77771 : Forces 13 101 10 [1,4,8,0,9,3,7,0,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step77772 : Forces 13 101 10 [1,4,8,0,0,3,7,9,0,6,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step77773 : Forces 13 101 10 [1,4,8,0,0,3,7,0,9,6,0,2] [] Required := by
  refine priced 10003 [(143,p 0x3262d431692a520e29062278e41862083102),(571,p 0x3262d431692a4a0e25061e68841842082102),(572,p 0x3262d431692a4a0e21061e68841842082102),(1143,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step77774 : Forces 13 101 10 [1,4,8,0,0,3,7,0,0,6,9,2] [] Required := by
  refine priced 4 [(1,p 0x2a89083884186922106),(1,p 0x4c84206922106)] ?_
  decide +kernel

theorem step36838 : Forces 13 101 9 [1,4,8,0,0,3,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step77769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77770⟩, step77771⟩, True.intro⟩, True.intro⟩, step77772⟩, step77773⟩, True.intro⟩, step77774⟩, True.intro⟩
  decide +kernel

theorem step77775 : Forces 13 101 10 [1,4,0,8,0,3,7,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step77776 : Forces 13 101 10 [1,4,9,8,0,3,7,0,0,6,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4655290712831120a40e51872883942),(690,p 0x64c5a8ca64a0e21061e3148),(1207,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step77777 : Forces 13 101 10 [1,4,0,8,9,3,7,0,0,6,0,2] [] Required := by
  refine priced 10006 [(227,p 0x3262d4659290714830941442083c718838c2),(228,p 0x3262d4659290714830941442083c618830c2),(909,p 0xc98b5154c841c420c24318818c2),(1363,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step214907 : Forces 13 101 12 [1,4,0,8,0,3,7,9,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step214908 : Forces 13 101 12 [1,4,11,8,0,3,7,9,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step214909 : Forces 13 101 12 [1,4,0,8,11,3,7,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step214910 : Forces 13 101 12 [1,4,0,8,0,3,7,9,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step214911 : Forces 13 101 12 [1,4,0,8,0,3,7,9,0,6,11,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step138009 : Forces 13 101 11 [1,4,0,8,0,3,7,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step214907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214908⟩, True.intro⟩, step214909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214910⟩, True.intro⟩, step214911⟩, True.intro⟩
  decide +kernel

theorem step77778 : Forces 13 101 10 [1,4,0,8,0,3,7,9,0,6,0,2] [] Required := by
  refine advance 5 7 ?_ step138009
  decide +kernel

theorem step77779 : Forces 13 101 10 [1,4,0,8,0,3,7,0,9,6,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step307563 : Forces 13 101 13 [1,4,0,8,0,3,7,0,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step307564 : Forces 13 101 13 [1,4,12,8,0,3,7,0,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307565 : Forces 13 101 13 [1,4,0,8,12,3,7,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step379968 : Forces 13 101 14 [1,4,0,8,0,3,7,12,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step379969 : Forces 13 101 14 [1,4,13,8,0,3,7,12,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step419905 : Forces 13 101 15 [1,4,0,8,13,3,7,12,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step419906 : Forces 13 101 15 [1,4,14,8,13,3,7,12,0,6,9,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step419907 : Forces 13 101 15 [1,4,0,8,13,3,7,12,14,6,9,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step379970 : Forces 13 101 14 [1,4,0,8,13,3,7,12,0,6,9,2] [] Required := by
  refine splitGap ?_ step419905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379971 : Forces 13 101 14 [1,4,0,8,0,3,7,12,13,6,9,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step307566 : Forces 13 101 13 [1,4,0,8,0,3,7,12,0,6,9,2] [] Required := by
  refine splitGap ?_ step379968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379969⟩, True.intro⟩, step379970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379972 : Forces 13 101 14 [1,4,0,8,0,3,7,0,12,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379973 : Forces 13 101 14 [1,4,13,8,0,3,7,0,12,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step419908 : Forces 13 101 15 [1,4,0,8,13,3,7,0,12,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step419909 : Forces 13 101 15 [1,4,14,8,13,3,7,0,12,6,9,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step419910 : Forces 13 101 15 [1,4,0,8,13,3,7,14,12,6,9,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step379974 : Forces 13 101 14 [1,4,0,8,13,3,7,0,12,6,9,2] [] Required := by
  refine splitGap ?_ step419908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379975 : Forces 13 101 14 [1,4,0,8,0,3,7,13,12,6,9,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step307567 : Forces 13 101 13 [1,4,0,8,0,3,7,0,12,6,9,2] [] Required := by
  refine splitGap ?_ step379972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379973⟩, True.intro⟩, step379974⟩, True.intro⟩, True.intro⟩, step379975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214912 : Forces 13 101 12 [1,4,0,8,0,3,7,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step307563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307564⟩, True.intro⟩, step307565⟩, True.intro⟩, True.intro⟩, step307566⟩, step307567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138010 : Forces 13 101 11 [1,4,0,8,0,3,7,0,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step214912
  decide +kernel

theorem step77780 : Forces 13 101 10 [1,4,0,8,0,3,7,0,0,6,9,2] [] Required := by
  refine advance 5 7 ?_ step138010
  decide +kernel

theorem step36839 : Forces 13 101 9 [1,4,0,8,0,3,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step77775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77776⟩, True.intro⟩, step77777⟩, True.intro⟩, True.intro⟩, step77778⟩, step77779⟩, True.intro⟩, step77780⟩, True.intro⟩
  decide +kernel

theorem step36840 : Forces 13 101 9 [1,4,0,0,8,3,7,0,0,6,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step77781 : Forces 13 101 10 [1,4,0,0,0,3,7,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step77782 : Forces 13 101 10 [1,4,9,0,0,3,7,8,0,6,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step214913 : Forces 13 101 12 [1,4,0,9,0,3,7,8,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step214914 : Forces 13 101 12 [1,4,11,9,0,3,7,8,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step214915 : Forces 13 101 12 [1,4,0,9,11,3,7,8,0,6,0,2] [] Required := by
  refine priced 10001 [(123,p 0x19316a326250312718930a494524844718838c2),(164,p 0xc98b519312814938a4984a4a44718838c2),(1803,p 0x19316a2a4a501c318818c2)] ?_
  decide +kernel

theorem step214916 : Forces 13 101 12 [1,4,0,9,0,3,7,8,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step307568 : Forces 13 101 13 [1,4,0,9,0,3,7,8,0,6,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step307569 : Forces 13 101 13 [1,4,12,9,0,3,7,8,0,6,11,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step307570 : Forces 13 101 13 [1,4,0,9,12,3,7,8,0,6,11,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step307571 : Forces 13 101 13 [1,4,0,9,0,3,7,8,12,6,11,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step214917 : Forces 13 101 12 [1,4,0,9,0,3,7,8,0,6,11,2] [] Required := by
  refine splitGap ?_ step307568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307569⟩, True.intro⟩, step307570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138011 : Forces 13 101 11 [1,4,0,9,0,3,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step214913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214914⟩, True.intro⟩, step214915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214916⟩, True.intro⟩, step214917⟩, True.intro⟩
  decide +kernel

theorem step77783 : Forces 13 101 10 [1,4,0,9,0,3,7,8,0,6,0,2] [] Required := by
  refine advance 5 7 ?_ step138011
  decide +kernel

theorem step77784 : Forces 13 101 10 [1,4,0,0,9,3,7,8,0,6,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step77785 : Forces 13 101 10 [1,4,0,0,0,3,7,8,9,6,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step77786 : Forces 13 101 10 [1,4,0,0,0,3,7,8,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step36841 : Forces 13 101 9 [1,4,0,0,0,3,7,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step77781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77782⟩, step77783⟩, step77784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step77785⟩, True.intro⟩, step77786⟩, True.intro⟩
  decide +kernel

theorem step77787 : Forces 13 101 10 [1,4,0,0,0,3,7,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step77788 : Forces 13 101 10 [1,4,9,0,0,3,7,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step77789 : Forces 13 101 10 [1,4,0,9,0,3,7,0,8,6,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step214918 : Forces 13 101 12 [1,4,0,0,9,3,7,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step214919 : Forces 13 101 12 [1,4,11,0,9,3,7,0,8,6,0,2] [] Required := by
  refine priced 9998 [(357,p 0x19316a18b499310718830a41498e41872083902),(2857,p 0x18b5884202108)] ?_
  decide +kernel

theorem step214920 : Forces 13 101 12 [1,4,0,11,9,3,7,0,8,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step214921 : Forces 13 101 12 [1,4,0,0,9,3,7,11,8,6,0,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step214922 : Forces 13 101 12 [1,4,0,0,9,3,7,0,8,6,11,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step138012 : Forces 13 101 11 [1,4,0,0,9,3,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step214918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214919⟩, step214920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214921⟩, True.intro⟩, True.intro⟩, step214922⟩, True.intro⟩
  decide +kernel

theorem step77790 : Forces 13 101 10 [1,4,0,0,9,3,7,0,8,6,0,2] [] Required := by
  refine advance 5 7 ?_ step138012
  decide +kernel

theorem step77791 : Forces 13 101 10 [1,4,0,0,0,3,7,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step77792 : Forces 13 101 10 [1,4,0,0,0,3,7,0,8,6,9,2] [] Required := by
  refine priced 10002 [(1429,p 0x54941c420c3cd24418820c2),(1428,p 0x842069218c6)] ?_
  decide +kernel

theorem step36842 : Forces 13 101 9 [1,4,0,0,0,3,7,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step77787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step77788⟩, step77789⟩, step77790⟩, True.intro⟩, True.intro⟩, step77791⟩, True.intro⟩, True.intro⟩, step77792⟩, True.intro⟩
  decide +kernel

theorem step36843 : Forces 13 101 9 [1,4,0,0,0,3,7,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16464 : Forces 13 101 8 [1,4,0,0,0,3,7,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step36837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36838⟩, step36839⟩, step36840⟩, True.intro⟩, True.intro⟩, step36841⟩, step36842⟩, True.intro⟩, step36843⟩, True.intro⟩
  decide +kernel

end Pure13L101
