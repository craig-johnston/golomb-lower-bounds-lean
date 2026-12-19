import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10221 : Forces 13 101 8 [1,2,0,6,0,4,0,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step10222 : Forces 13 101 8 [1,2,7,6,0,4,0,0,0,0,0,5] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step10223 : Forces 13 101 8 [1,2,0,6,7,4,0,0,0,0,0,5] [] Required := by
  refine priced 9997 [(333,p 0xcb2cb2a94730839441c834618830c2),(167,p 0xcb2cae992730839439c824418820c2),(333,p 0x6596554c839839ca24418820c2),(167,p 0x6595d544839839ca24418820c2),(333,p 0x6595d344839839ca24418820c2)] ?_
  decide +kernel

theorem step10224 : Forces 13 101 8 [1,2,0,6,0,4,7,0,0,0,0,5] [] Required := by
  refine priced 6 [(1,p 0xcb2baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step10225 : Forces 13 101 8 [1,2,0,6,0,4,0,7,0,0,0,5] [] Required := by
  refine priced 9997 [(526,p 0xcb2c98941728e622414834618830c2),(176,p 0xcb2b94941320e61e314824418820c2),(263,p 0xcb2b94941320e61a314824418820c2),(175,p 0xcb2a92941120e61a314824418820c2),(88,p 0x5ca52839ce),(263,p 0x2e5294)] ?_
  decide +kernel

theorem step10226 : Forces 13 101 8 [1,2,0,6,0,4,0,0,7,0,0,5] [] Required := by
  refine priced 9997 [(333,p 0xcb2629265528e622414834618830c2),(167,p 0xcb262925d324e622394824418820c2),(333,p 0xcb2629255320e61e314824418820c2),(167,p 0xcb25a9255120e61e314824418820c2),(333,p 0xcb25a924d120e61e314824418820c2)] ?_
  decide +kernel

theorem step10227 : Forces 13 101 8 [1,2,0,6,0,4,0,0,0,7,0,5] [] Required := by
  refine priced 9997 [(333,p 0xc98b51965728e622414834618830c2),(334,p 0xc98b51955320e61e394824418820c2),(666,p 0xc98b51755120e61e314824418820c2)] ?_
  decide +kernel

theorem step21766 : Forces 13 101 9 [1,2,0,6,0,4,0,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step21767 : Forces 13 101 9 [1,2,8,6,0,4,0,0,0,0,7,5] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step21768 : Forces 13 101 9 [1,2,0,6,8,4,0,0,0,0,7,5] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step21769 : Forces 13 101 9 [1,2,0,6,0,4,8,0,0,0,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step49349 : Forces 13 101 10 [1,2,0,6,0,4,0,8,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49350 : Forces 13 101 10 [1,2,9,6,0,4,0,8,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49351 : Forces 13 101 10 [1,2,0,6,9,4,0,8,0,0,7,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49352 : Forces 13 101 10 [1,2,0,6,0,4,9,8,0,0,7,5] [] Required := by
  refine priced 10003 [(417,p 0x1964c4a05a4e292622414834618830c2),(694,p 0xcae525025271e314824418820c2),(139,p 0x65525281e314824418820c2)] ?_
  decide +kernel

theorem step49353 : Forces 13 101 10 [1,2,0,6,0,4,0,8,9,0,7,5] [] Required := by
  refine priced 10003 [(417,p 0x19314918a41728e626414834618830c2),(83,p 0x19314918a41524e622394834618830c2),(667,p 0x192d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step100022 : Forces 13 101 11 [1,2,0,6,0,4,0,8,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100023 : Forces 13 101 11 [1,2,10,6,0,4,0,8,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100024 : Forces 13 101 11 [1,2,0,6,10,4,0,8,0,9,7,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step165717 : Forces 13 101 12 [1,2,0,6,0,4,10,8,0,9,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165718 : Forces 13 101 12 [1,2,11,6,0,4,10,8,0,9,7,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step165719 : Forces 13 101 12 [1,2,0,6,11,4,10,8,0,9,7,5] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step165720 : Forces 13 101 12 [1,2,0,6,0,4,10,8,11,9,7,5] [] Required := by
  refine priced 10006 [(159,p 0x2649483c718838c2),(635,p 0x1e394824418820c2),(635,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step100025 : Forces 13 101 11 [1,2,0,6,0,4,10,8,0,9,7,5] [] Required := by
  refine splitGap ?_ step165717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165718⟩, True.intro⟩, step165719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100026 : Forces 13 101 11 [1,2,0,6,0,4,0,8,10,9,7,5] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step49354 : Forces 13 101 10 [1,2,0,6,0,4,0,8,0,9,7,5] [] Required := by
  refine splitGap ?_ step100022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100023⟩, True.intro⟩, step100024⟩, True.intro⟩, step100025⟩, True.intro⟩, step100026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21770 : Forces 13 101 9 [1,2,0,6,0,4,0,8,0,0,7,5] [] Required := by
  refine splitGap ?_ step49349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49350⟩, True.intro⟩, step49351⟩, True.intro⟩, step49352⟩, True.intro⟩, step49353⟩, step49354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21771 : Forces 13 101 9 [1,2,0,6,0,4,0,0,8,0,7,5] [] Required := by
  refine priced 10002 [(417,p 0x32629265524e622394834618830c2),(416,p 0x32629255324e61e394824418820c2),(417,p 0x32629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step49355 : Forces 13 101 10 [1,2,0,6,0,4,0,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49356 : Forces 13 101 10 [1,2,9,6,0,4,0,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49357 : Forces 13 101 10 [1,2,0,6,9,4,0,0,0,8,7,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step49358 : Forces 13 101 10 [1,2,0,6,0,4,9,0,0,8,7,5] [] Required := by
  refine priced 10002 [(238,p 0xcb25a0e290622414834618830c2),(714,p 0xcaa4a0e21061e394824418820c2),(477,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step100027 : Forces 13 101 11 [1,2,0,6,0,4,0,9,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100028 : Forces 13 101 11 [1,2,10,6,0,4,0,9,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100029 : Forces 13 101 11 [1,2,0,6,10,4,0,9,0,8,7,5] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step165721 : Forces 13 101 12 [1,2,0,6,0,4,10,9,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165722 : Forces 13 101 12 [1,2,11,6,0,4,10,9,0,8,7,5] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step165723 : Forces 13 101 12 [1,2,0,6,11,4,10,9,0,8,7,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step165724 : Forces 13 101 12 [1,2,0,6,0,4,10,9,11,8,7,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step100030 : Forces 13 101 11 [1,2,0,6,0,4,10,9,0,8,7,5] [] Required := by
  refine splitGap ?_ step165721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165722⟩, True.intro⟩, step165723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100031 : Forces 13 101 11 [1,2,0,6,0,4,0,9,10,8,7,5] [] Required := by
  refine priced 10003 [(556,p 0x1528e622394834618830c2),(555,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step49359 : Forces 13 101 10 [1,2,0,6,0,4,0,9,0,8,7,5] [] Required := by
  refine splitGap ?_ step100027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100028⟩, True.intro⟩, step100029⟩, True.intro⟩, step100030⟩, True.intro⟩, step100031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49360 : Forces 13 101 10 [1,2,0,6,0,4,0,0,9,8,7,5] [] Required := by
  refine priced 9999 [(167,p 0x65728e626414834618830c2),(166,p 0x65524e622394834618830c2),(667,p 0x55320e61e394824418820c2),(333,p 0x55120e61a314824418820c2)] ?_
  decide +kernel

theorem step21772 : Forces 13 101 9 [1,2,0,6,0,4,0,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step49355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49356⟩, True.intro⟩, step49357⟩, True.intro⟩, step49358⟩, step49359⟩, step49360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10228 : Forces 13 101 8 [1,2,0,6,0,4,0,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21767⟩, True.intro⟩, step21768⟩, True.intro⟩, step21769⟩, step21770⟩, step21771⟩, step21772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4097 : Forces 13 101 7 [1,2,0,6,0,4,0,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10222⟩, True.intro⟩, step10223⟩, True.intro⟩, step10224⟩, step10225⟩, step10226⟩, step10227⟩, step10228⟩, True.intro⟩
  decide +kernel

theorem step10229 : Forces 13 101 8 [1,2,0,0,6,4,0,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f2c518828c2),(1,p 0x196594d320e60e728d24418820c2),(1,p 0xcb29a688e730b1c318818c2)] ?_
  decide +kernel

theorem step10230 : Forces 13 101 8 [1,2,7,0,6,4,0,0,0,0,0,5] [] Required := by
  refine collision 0 3 4 6 10 ?_
  decide +kernel

theorem step10231 : Forces 13 101 8 [1,2,0,7,6,4,0,0,0,0,0,5] [] Required := by
  refine priced 10001 [(206,p 0xcb2cb2a94730939441c83c718838c2),(103,p 0xcb2cb2992730839441c83c618830c2),(516,p 0xcb2cb2992730839439c82c518828c2),(103,p 0xcb2caa992730839439c82c518828c2)] ?_
  decide +kernel

theorem step10232 : Forces 13 101 8 [1,2,0,0,6,4,7,0,0,0,0,5] [] Required := by
  refine priced 9998 [(267,p 0xcb2cb2620e2d061482913c718838c2),(266,p 0xcb2cb25a0e290614828f3c718838c2),(534,p 0x32caa890838b1c318818c2),(133,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step10233 : Forces 13 101 8 [1,2,0,0,6,4,0,7,0,0,0,5] [] Required := by
  refine priced 10003 [(667,p 0xcb2c98941524e612728f34618830c2),(666,p 0xcb2a9294111ce60e728b1c318818c2),(667,p 0x2e5294)] ?_
  decide +kernel

theorem step10234 : Forces 13 101 8 [1,2,0,0,6,4,0,0,7,0,0,5] [] Required := by
  refine priced 99 [(3,p 0xcb2629265728e612728f34618830c2),(4,p 0xcb2629265524e612728f34618830c2),(4,p 0xcb25a924cf1ce60e728b1c318818c2),(1,p 0x195ca52489e39cc1c318818c2),(2,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step10235 : Forces 13 101 8 [1,2,0,0,6,4,0,0,0,7,0,5] [] Required := by
  refine priced 10003 [(444,p 0xc98b51965528e612728f34618830c2),(223,p 0xc98b51965324e610728f34618830c2),(666,p 0xc98b5154d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step21773 : Forces 13 101 9 [1,2,0,0,6,4,0,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step21774 : Forces 13 101 9 [1,2,8,0,6,4,0,0,0,0,7,5] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step21775 : Forces 13 101 9 [1,2,0,8,6,4,0,0,0,0,7,5] [] Required := by
  refine priced 9999 [(526,p 0x32cb2a92730839441c834618830c2),(176,p 0x32cae992730839441c834618830c2),(175,p 0x32cae990730739439c82c518828c2),(702,p 0x2e9a239ce),(526,p 0x5494a439ce)] ?_
  decide +kernel

theorem step21776 : Forces 13 101 9 [1,2,0,0,6,4,8,0,0,0,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step49361 : Forces 13 101 10 [1,2,0,0,6,4,0,8,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49362 : Forces 13 101 10 [1,2,9,0,6,4,0,8,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49363 : Forces 13 101 10 [1,2,0,9,6,4,0,8,0,0,7,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49364 : Forces 13 101 10 [1,2,0,0,6,4,9,8,0,0,7,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49365 : Forces 13 101 10 [1,2,0,0,6,4,0,8,9,0,7,5] [] Required := by
  refine priced 10004 [(725,p 0x19314918a41528e612728f34618830c2),(145,p 0x192d4914a41120e60e728b1c318818c2),(289,p 0x64a52478e73091c318818c2)] ?_
  decide +kernel

theorem step165725 : Forces 13 101 12 [1,2,0,0,6,4,0,8,0,9,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step165726 : Forces 13 101 12 [1,2,11,0,6,4,0,8,0,9,7,5] [] Required := by
  refine priced 9998 [(588,p 0x64c4a0992730839478c41862083102),(1765,p 0x264a503c73982108),(588,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step165727 : Forces 13 101 12 [1,2,0,11,6,4,0,8,0,9,7,5] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step165728 : Forces 13 101 12 [1,2,0,0,6,4,11,8,0,9,7,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step165729 : Forces 13 101 12 [1,2,0,0,6,4,0,8,11,9,7,5] [] Required := by
  refine priced 42 [(3,p 0x1528e612728f34618830c2),(1,p 0x111ce60e728b1c318818c2),(1,p 0x78e73091c318818c2)] ?_
  decide +kernel

theorem step100032 : Forces 13 101 11 [1,2,0,0,6,4,0,8,0,9,7,5] [] Required := by
  refine splitGap ?_ step165725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165726⟩, step165727⟩, True.intro⟩, True.intro⟩, step165728⟩, True.intro⟩, step165729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49366 : Forces 13 101 10 [1,2,0,0,6,4,0,8,0,9,7,5] [] Required := by
  refine advance 4 6 ?_ step100032
  decide +kernel

theorem step21777 : Forces 13 101 9 [1,2,0,0,6,4,0,8,0,0,7,5] [] Required := by
  refine splitGap ?_ step49361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49362⟩, step49363⟩, True.intro⟩, True.intro⟩, step49364⟩, True.intro⟩, step49365⟩, step49366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21778 : Forces 13 101 9 [1,2,0,0,6,4,0,0,8,0,7,5] [] Required := by
  refine priced 10003 [(702,p 0x32629265528e612728f34618830c2),(351,p 0x325a924cf1ce60e728b1c318818c2),(175,p 0x2e529244f1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step49367 : Forces 13 101 10 [1,2,0,0,6,4,0,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step49368 : Forces 13 101 10 [1,2,9,0,6,4,0,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49369 : Forces 13 101 10 [1,2,0,9,6,4,0,0,0,8,7,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step49370 : Forces 13 101 10 [1,2,0,0,6,4,9,0,0,8,7,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step165730 : Forces 13 101 12 [1,2,0,0,6,4,0,9,0,8,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step165731 : Forces 13 101 12 [1,2,11,0,6,4,0,9,0,8,7,5] [] Required := by
  refine priced 9998 [(588,p 0x64c4a0992730839478c41862083102),(1765,p 0x264a503c73982108),(588,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step165732 : Forces 13 101 12 [1,2,0,11,6,4,0,9,0,8,7,5] [] Required := by
  refine priced 9997 [(568,p 0x64c4a0a94730939441c834618830c2),(227,p 0x64c4a0992730839439c834618830c2),(114,p 0x2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step165733 : Forces 13 101 12 [1,2,0,0,6,4,11,9,0,8,7,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step165734 : Forces 13 101 12 [1,2,0,0,6,4,0,9,11,8,7,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step100033 : Forces 13 101 11 [1,2,0,0,6,4,0,9,0,8,7,5] [] Required := by
  refine splitGap ?_ step165730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165731⟩, step165732⟩, True.intro⟩, True.intro⟩, step165733⟩, True.intro⟩, step165734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49371 : Forces 13 101 10 [1,2,0,0,6,4,0,9,0,8,7,5] [] Required := by
  refine advance 4 6 ?_ step100033
  decide +kernel

theorem step49372 : Forces 13 101 10 [1,2,0,0,6,4,0,0,9,8,7,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step21779 : Forces 13 101 9 [1,2,0,0,6,4,0,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step49367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49368⟩, step49369⟩, True.intro⟩, True.intro⟩, step49370⟩, step49371⟩, step49372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10236 : Forces 13 101 8 [1,2,0,0,6,4,0,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21774⟩, step21775⟩, True.intro⟩, True.intro⟩, step21776⟩, step21777⟩, step21778⟩, step21779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4098 : Forces 13 101 7 [1,2,0,0,6,4,0,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10230⟩, step10231⟩, True.intro⟩, True.intro⟩, step10232⟩, step10233⟩, step10234⟩, step10235⟩, step10236⟩, True.intro⟩
  decide +kernel

theorem step10237 : Forces 13 101 8 [1,2,0,0,0,4,6,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step10238 : Forces 13 101 8 [1,2,7,0,0,4,6,0,0,0,0,5] [] Required := by
  refine collision 0 3 5 7 10 ?_
  decide +kernel

theorem step10239 : Forces 13 101 8 [1,2,0,7,0,4,6,0,0,0,0,5] [] Required := by
  refine priced 6 [(1,p 0xcb2baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step10240 : Forces 13 101 8 [1,2,0,0,7,4,6,0,0,0,0,5] [] Required := by
  refine priced 9998 [(267,p 0xcb2cb2620e2d061482913c718838c2),(266,p 0xcb2cb25a0e290614828f3c718838c2),(534,p 0x32caa890838b1c318818c2),(133,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step10241 : Forces 13 101 8 [1,2,0,0,0,4,6,7,0,0,0,5] [] Required := by
  refine priced 10005 [(233,p 0xcb2c98940c49c624c5513c618830c2),(232,p 0xcb2c96940a49c524c44f24418820c2),(698,p 0x6595494a04a4e3cd24418820c2),(465,p 0xcae4a523491c318818c2),(232,p 0x5ca5282108)] ?_
  decide +kernel

theorem step10242 : Forces 13 101 8 [1,2,0,0,0,4,6,0,7,0,0,5] [] Required := by
  refine priced 99 [(2,p 0xcb2629264c41c5a0c4d13c718838c2),(2,p 0xcb2629254941c4a0c44f24418820c2),(8,p 0xcb262924c941c420c3cd24418820c2),(3,p 0x657294926420e3c91c318818c2)] ?_
  decide +kernel

theorem step21780 : Forces 13 101 9 [1,2,0,0,0,4,6,0,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step21781 : Forces 13 101 9 [1,2,8,0,0,4,6,0,0,7,0,5] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step21782 : Forces 13 101 9 [1,2,0,8,0,4,6,0,0,7,0,5] [] Required := by
  refine priced 10002 [(1250,p 0x64c5a8caa4a0e21061e394824418820c2),(417,p 0x64c5a8aa6420e21061e394824418820c2),(833,p 0xb5ac4210)] ?_
  decide +kernel

theorem step21783 : Forces 13 101 9 [1,2,0,0,8,4,6,0,0,7,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step21784 : Forces 13 101 9 [1,2,0,0,0,4,6,8,0,7,0,5] [] Required := by
  refine priced 10002 [(139,p 0x64c5a8c98940c49c624c5513c718838c2),(833,p 0x64c5a8b94940949c4a4c44d24418820c2),(417,p 0x19316a2a4a503cd24418820c2),(139,p 0x19316a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step21785 : Forces 13 101 9 [1,2,0,0,0,4,6,0,8,7,0,5] [] Required := by
  refine priced 9996 [(227,p 0x64c5a862d264c41c5a0c5513c718838c2),(76,p 0x64c5a862d254a41c4a0c44d24418820c2),(909,p 0x64c5a862d24c941c420c3cd24418820c2),(227,p 0x192d6a26420e3c91c318818c2)] ?_
  decide +kernel

theorem step49373 : Forces 13 101 10 [1,2,0,0,0,4,6,0,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step49374 : Forces 13 101 10 [1,2,9,0,0,4,6,0,0,7,8,5] [] Required := by
  refine priced 10 [(1,p 0xca64a0e21061e68841842082102),(1,p 0x4d3210710830f24420c2104),(1,p 0x1321081a2108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step49375 : Forces 13 101 10 [1,2,0,9,0,4,6,0,0,7,8,5] [] Required := by
  refine priced 6 [(1,p 0xbaa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49376 : Forces 13 101 10 [1,2,0,0,9,4,6,0,0,7,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step49377 : Forces 13 101 10 [1,2,0,0,0,4,6,9,0,7,8,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step49378 : Forces 13 101 10 [1,2,0,0,0,4,6,0,9,7,8,5] [] Required := by
  refine priced 9999 [(245,p 0x64c41c620c5513c718838c2),(147,p 0x54941c4a0c44d24418820c2),(784,p 0x4c941c420c3cd24418820c2),(49,p 0x42103c91c318818c2),(197,p 0x42103491c318818c2)] ?_
  decide +kernel

theorem step21786 : Forces 13 101 9 [1,2,0,0,0,4,6,0,0,7,8,5] [] Required := by
  refine splitGap ?_ step49373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49374⟩, step49375⟩, step49376⟩, True.intro⟩, True.intro⟩, step49377⟩, step49378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10243 : Forces 13 101 8 [1,2,0,0,0,4,6,0,0,7,0,5] [] Required := by
  refine splitGap ?_ step21780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21781⟩, step21782⟩, step21783⟩, True.intro⟩, True.intro⟩, step21784⟩, step21785⟩, True.intro⟩, step21786⟩, True.intro⟩
  decide +kernel

theorem step21787 : Forces 13 101 9 [1,2,0,0,0,4,6,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step21788 : Forces 13 101 9 [1,2,8,0,0,4,6,0,0,0,7,5] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step21789 : Forces 13 101 9 [1,2,0,8,0,4,6,0,0,0,7,5] [] Required := by
  refine priced 6 [(1,p 0x32baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step21790 : Forces 13 101 9 [1,2,0,0,8,4,6,0,0,0,7,5] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step21791 : Forces 13 101 9 [1,2,0,0,0,4,6,8,0,0,7,5] [] Required := by
  refine priced 99 [(1,p 0x32c98940c49c5a4c4d13c718838c2),(8,p 0x32b94940949c4a4c44d24418820c2),(3,p 0x195c94a04a4e3cd24418820c2),(6,p 0xca64a5034b1c318818c2),(4,p 0xa5282108)] ?_
  decide +kernel

theorem step49379 : Forces 13 101 10 [1,2,0,0,0,4,6,0,8,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step49380 : Forces 13 101 10 [1,2,9,0,0,4,6,0,8,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49381 : Forces 13 101 10 [1,2,0,9,0,4,6,0,8,0,7,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step49382 : Forces 13 101 10 [1,2,0,0,9,4,6,0,8,0,7,5] [] Required := by
  refine priced 10007 [(370,p 0x19314932620e2d061482913c718838c2),(186,p 0x193149325a0e29061282913c718838c2),(555,p 0x1729491084091c318818c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step49383 : Forces 13 101 10 [1,2,0,0,0,4,6,9,8,0,7,5] [] Required := by
  refine priced 9999 [(245,p 0x19314918a40c51c628c5513c718838c2),(147,p 0x64c524529044d24418820c2),(784,p 0x3262923cd24418820c2),(49,p 0x2e52923c91c318818c2),(197,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step49384 : Forces 13 101 10 [1,2,0,0,0,4,6,0,8,9,7,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21792 : Forces 13 101 9 [1,2,0,0,0,4,6,0,8,0,7,5] [] Required := by
  refine splitGap ?_ step49379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49380⟩, step49381⟩, step49382⟩, True.intro⟩, True.intro⟩, step49383⟩, True.intro⟩, step49384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49385 : Forces 13 101 10 [1,2,0,0,0,4,6,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step49386 : Forces 13 101 10 [1,2,9,0,0,4,6,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49387 : Forces 13 101 10 [1,2,0,9,0,4,6,0,0,8,7,5] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e250622394824418820c2),(834,p 0xba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step49388 : Forces 13 101 10 [1,2,0,0,9,4,6,0,0,8,7,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step49389 : Forces 13 101 10 [1,2,0,0,0,4,6,9,0,8,7,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step49390 : Forces 13 101 10 [1,2,0,0,0,4,6,0,9,8,7,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21793 : Forces 13 101 9 [1,2,0,0,0,4,6,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step49385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49386⟩, step49387⟩, step49388⟩, True.intro⟩, True.intro⟩, step49389⟩, step49390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10244 : Forces 13 101 8 [1,2,0,0,0,4,6,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21788⟩, step21789⟩, step21790⟩, True.intro⟩, True.intro⟩, step21791⟩, step21792⟩, step21793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4099 : Forces 13 101 7 [1,2,0,0,0,4,6,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10238⟩, step10239⟩, step10240⟩, True.intro⟩, True.intro⟩, step10241⟩, step10242⟩, step10243⟩, step10244⟩, True.intro⟩
  decide +kernel

end Pure13L101
