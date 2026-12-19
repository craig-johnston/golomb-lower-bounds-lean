import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98483 : Forces 13 101 10 [3,5,0,1,0,0,0,0,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca69a239482c518828c2),(1,p 0x329a689e314824418820c2),(1,p 0x269a279a29481c318818c2)] ?_
  decide +kernel

theorem step98484 : Forces 13 101 10 [3,5,9,1,0,0,0,0,0,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x196534d11ca40a51852882942),(1,p 0x329a689e3148),(1,p 0x269a279a2948)] ?_
  decide +kernel

theorem step98485 : Forces 13 101 10 [3,5,0,1,9,0,0,0,0,7,4,2] [] Required := by
  refine priced 10000 [(189,p 0x195d344731439882c518828c2),(566,p 0x194d144731439882c518828c2),(188,p 0x194d13c631431882c518828c2),(755,p 0x4d13c631820c6),(3208,p 0x2689e318c),(754,p 0x9a239ce)] ?_
  decide +kernel

theorem step98486 : Forces 13 101 10 [3,5,0,1,0,9,0,0,0,7,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x194d120e61a314824418820c2),(1666,p 0x4d11ce7162948),(1667,p 0x2239ce)] ?_
  decide +kernel

theorem step164559 : Forces 13 101 11 [3,5,0,1,0,0,9,0,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step164560 : Forces 13 101 11 [3,5,10,1,0,0,9,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step164561 : Forces 13 101 11 [3,5,0,1,10,0,9,0,0,7,4,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step164562 : Forces 13 101 11 [3,5,0,1,0,10,9,0,0,7,4,2] [] Required := by
  refine priced 10002 [(1667,p 0xca6420e21061a314824418820c2),(1666,p 0x132108162948),(1667,p 0x4210)] ?_
  decide +kernel

theorem step348105 : Forces 13 101 13 [3,5,0,1,0,0,9,10,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step348106 : Forces 13 101 13 [3,5,12,1,0,0,9,10,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step348107 : Forces 13 101 13 [3,5,0,1,12,0,9,10,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step431787 : Forces 13 101 15 [3,5,0,1,0,12,9,10,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step431788 : Forces 13 101 15 [3,5,14,1,0,12,9,10,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step449203 : Forces 13 101 17 [3,5,0,1,14,12,9,10,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449204 : Forces 13 101 17 [3,5,16,1,14,12,9,10,0,7,4,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step449205 : Forces 13 101 17 [3,5,0,1,14,12,9,10,16,7,4,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step444391 : Forces 13 101 16 [3,5,0,1,14,12,9,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step449203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431789 : Forces 13 101 15 [3,5,0,1,14,12,9,10,0,7,4,2] [] Required := by
  refine advance 3 5 ?_ step444391
  decide +kernel

theorem step431790 : Forces 13 101 15 [3,5,0,1,0,12,9,10,14,7,4,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step403281 : Forces 13 101 14 [3,5,0,1,0,12,9,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step431787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431788⟩, True.intro⟩, step431789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348108 : Forces 13 101 13 [3,5,0,1,0,12,9,10,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step403281
  decide +kernel

theorem step348109 : Forces 13 101 13 [3,5,0,1,0,0,9,10,12,7,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step251704 : Forces 13 101 12 [3,5,0,1,0,0,9,10,0,7,4,2] [] Required := by
  refine splitGap ?_ step348105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348106⟩, True.intro⟩, step348107⟩, step348108⟩, True.intro⟩, True.intro⟩, step348109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164563 : Forces 13 101 11 [3,5,0,1,0,0,9,10,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step251704
  decide +kernel

theorem step164564 : Forces 13 101 11 [3,5,0,1,0,0,9,0,10,7,4,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step98487 : Forces 13 101 10 [3,5,0,1,0,0,9,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step164559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164560⟩, True.intro⟩, step164561⟩, step164562⟩, True.intro⟩, step164563⟩, step164564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98488 : Forces 13 101 10 [3,5,0,1,0,0,0,9,0,7,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1931282689e39482c518820c2),(715,p 0x1925282289a314824418820c2),(1428,p 0x79a294a)] ?_
  decide +kernel

theorem step98489 : Forces 13 101 10 [3,5,0,1,0,0,0,0,9,7,4,2] [] Required := by
  refine priced 8 [(1,p 0xba689e39482c518820c2),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step48162 : Forces 13 101 9 [3,5,0,1,0,0,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step98483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98484⟩, True.intro⟩, step98485⟩, step98486⟩, step98487⟩, step98488⟩, step98489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21049 : Forces 13 101 8 [3,5,0,1,0,0,0,0,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step48162
  decide +kernel

theorem step3729 : Forces 13 101 6 [3,0,5,1,0,0,0,0,0,0,4,2] [] Required := by
  refine collision 2 4 10 12 6 ?_
  decide +kernel

theorem step3730 : Forces 13 101 6 [3,0,0,1,5,0,0,0,0,0,4,2] [] Required := by
  refine collision 3 5 10 12 6 ?_
  decide +kernel

theorem step21050 : Forces 13 101 8 [3,0,0,1,0,5,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step48163 : Forces 13 101 9 [3,7,0,1,0,5,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48164 : Forces 13 101 9 [3,7,8,1,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48165 : Forces 13 101 9 [3,7,0,1,8,5,0,0,0,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x32cb2a92730839441c83c618830c2),(385,p 0xba689e39cc)] ?_
  decide +kernel

theorem step98490 : Forces 13 101 10 [3,7,0,1,0,5,8,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step98491 : Forces 13 101 10 [3,7,9,1,0,5,8,0,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98492 : Forces 13 101 10 [3,7,0,1,9,5,8,0,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251705 : Forces 13 101 12 [3,7,0,1,0,5,8,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251706 : Forces 13 101 12 [3,7,11,1,0,5,8,9,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step251707 : Forces 13 101 12 [3,7,0,1,11,5,8,9,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step251708 : Forces 13 101 12 [3,7,0,1,0,5,8,9,11,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step251709 : Forces 13 101 12 [3,7,0,1,0,5,8,9,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step164565 : Forces 13 101 11 [3,7,0,1,0,5,8,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step251705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251706⟩, True.intro⟩, step251707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251708⟩, step251709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98493 : Forces 13 101 10 [3,7,0,1,0,5,8,9,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step164565
  decide +kernel

theorem step98494 : Forces 13 101 10 [3,7,0,1,0,5,8,0,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x193149324a0e25061e394834518820c2),(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step98495 : Forces 13 101 10 [3,7,0,1,0,5,8,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step48166 : Forces 13 101 9 [3,7,0,1,0,5,8,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98491⟩, True.intro⟩, step98492⟩, True.intro⟩, True.intro⟩, step98493⟩, step98494⟩, step98495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98496 : Forces 13 101 10 [3,7,0,1,0,5,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98497 : Forces 13 101 10 [3,7,9,1,0,5,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98498 : Forces 13 101 10 [3,7,0,1,9,5,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251710 : Forces 13 101 12 [3,7,0,1,0,5,9,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251711 : Forces 13 101 12 [3,7,11,1,0,5,9,8,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step251712 : Forces 13 101 12 [3,7,0,1,11,5,9,8,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 17 ?_
  decide +kernel

theorem step251713 : Forces 13 101 12 [3,7,0,1,0,5,9,8,11,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step251714 : Forces 13 101 12 [3,7,0,1,0,5,9,8,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step164566 : Forces 13 101 11 [3,7,0,1,0,5,9,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step251710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251711⟩, True.intro⟩, step251712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251713⟩, step251714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98499 : Forces 13 101 10 [3,7,0,1,0,5,9,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step164566
  decide +kernel

theorem step98500 : Forces 13 101 10 [3,7,0,1,0,5,0,8,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e61e394834518820c2),(1,p 0x19314914a41324e61e39482c418820c2)] ?_
  decide +kernel

theorem step251715 : Forces 13 101 12 [3,7,0,1,0,5,0,8,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251716 : Forces 13 101 12 [3,7,11,1,0,5,0,8,0,9,4,2] [] Required := by
  refine priced 10000 [(217,p 0x64c4a0990730f18a40c51862882942),(870,p 0xc92941320e61e3148),(217,p 0xc92941120e61a3148),(870,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step251717 : Forces 13 101 12 [3,7,0,1,11,5,0,8,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step348110 : Forces 13 101 13 [3,7,0,1,0,5,11,8,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348111 : Forces 13 101 13 [3,7,12,1,0,5,11,8,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step348112 : Forces 13 101 13 [3,7,0,1,12,5,11,8,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348113 : Forces 13 101 13 [3,7,0,1,0,5,11,8,12,9,4,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step251718 : Forces 13 101 12 [3,7,0,1,0,5,11,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step348110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348111⟩, True.intro⟩, step348112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251719 : Forces 13 101 12 [3,7,0,1,0,5,0,8,11,9,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164567 : Forces 13 101 11 [3,7,0,1,0,5,0,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step251715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251716⟩, True.intro⟩, step251717⟩, True.intro⟩, step251718⟩, True.intro⟩, step251719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98501 : Forces 13 101 10 [3,7,0,1,0,5,0,8,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step164567
  decide +kernel

theorem step48167 : Forces 13 101 9 [3,7,0,1,0,5,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step98496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98497⟩, True.intro⟩, step98498⟩, True.intro⟩, step98499⟩, True.intro⟩, step98500⟩, step98501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48168 : Forces 13 101 9 [3,7,0,1,0,5,0,0,8,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e39482c518820c2)] ?_
  decide +kernel

theorem step98502 : Forces 13 101 10 [3,7,0,1,0,5,0,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98503 : Forces 13 101 10 [3,7,9,1,0,5,0,0,0,8,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98504 : Forces 13 101 10 [3,7,0,1,9,5,0,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step98505 : Forces 13 101 10 [3,7,0,1,0,5,9,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step251720 : Forces 13 101 12 [3,7,0,1,0,5,0,9,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251721 : Forces 13 101 12 [3,7,11,1,0,5,0,9,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step251722 : Forces 13 101 12 [3,7,0,1,11,5,0,9,0,8,4,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403282 : Forces 13 101 14 [3,7,0,1,0,5,11,9,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403283 : Forces 13 101 14 [3,7,13,1,0,5,11,9,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step403284 : Forces 13 101 14 [3,7,0,1,13,5,11,9,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step403285 : Forces 13 101 14 [3,7,0,1,0,5,11,9,13,8,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step348114 : Forces 13 101 13 [3,7,0,1,0,5,11,9,0,8,4,2] [] Required := by
  refine splitGap ?_ step403282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403283⟩, True.intro⟩, step403284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251723 : Forces 13 101 12 [3,7,0,1,0,5,11,9,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step348114
  decide +kernel

theorem step251724 : Forces 13 101 12 [3,7,0,1,0,5,0,9,11,8,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164568 : Forces 13 101 11 [3,7,0,1,0,5,0,9,0,8,4,2] [] Required := by
  refine splitGap ?_ step251720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251721⟩, True.intro⟩, step251722⟩, True.intro⟩, step251723⟩, True.intro⟩, step251724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98506 : Forces 13 101 10 [3,7,0,1,0,5,0,9,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step164568
  decide +kernel

theorem step98507 : Forces 13 101 10 [3,7,0,1,0,5,0,0,9,8,4,2] [] Required := by
  refine priced 16 [(1,p 0x65324e61e394834518820c2),(1,p 0x55324e61e39482c418820c2)] ?_
  decide +kernel

theorem step48169 : Forces 13 101 9 [3,7,0,1,0,5,0,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step98502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98503⟩, True.intro⟩, step98504⟩, True.intro⟩, step98505⟩, step98506⟩, step98507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21051 : Forces 13 101 8 [3,7,0,1,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48164⟩, True.intro⟩, step48165⟩, True.intro⟩, step48166⟩, step48167⟩, step48168⟩, step48169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21052 : Forces 13 101 8 [3,0,7,1,0,5,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(198,p 0x6596592ce622414820a31a3082),(39,p 0x65965724e61e39481ca3162882),(237,p 0x6595d520e61e314818a3162882),(40,p 0x6595d320e61e314818a3122082),(277,p 0x6594d320e61e314814a3122082),(39,p 0x6594d320e61a314814a3122082),(296,p 0x6554d120e61a294814a3122082),(317,p 0x32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step21053 : Forces 13 101 8 [3,0,0,1,7,5,0,0,0,0,4,2] [] Required := by
  refine priced 9998 [(526,p 0x65965324e610728839079a3082),(351,p 0x65965324e61072873905962882),(351,p 0x62944511ce60a1082)] ?_
  decide +kernel

theorem step21054 : Forces 13 101 8 [3,0,0,1,0,5,7,0,0,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x65954941c420c3c72905922082),(1428,p 0x84201084)] ?_
  decide +kernel

theorem step48170 : Forces 13 101 9 [3,0,0,1,0,5,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step98508 : Forces 13 101 10 [3,8,0,1,0,5,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98509 : Forces 13 101 10 [3,8,9,1,0,5,0,7,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step98510 : Forces 13 101 10 [3,8,0,1,9,5,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(789,p 0x1964c4a0992730839441c834618828c2),(264,p 0x196494a0890730739439c824418818c2),(263,p 0x1925291e39cc)] ?_
  decide +kernel

theorem step164569 : Forces 13 101 11 [3,8,0,1,0,5,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step164570 : Forces 13 101 11 [3,8,10,1,0,5,9,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step164571 : Forces 13 101 11 [3,8,0,1,10,5,9,7,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 16 ?_
  decide +kernel

theorem step164572 : Forces 13 101 11 [3,8,0,1,0,5,9,7,10,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0x64c5246290294722414834518828c2),(333,p 0x3262922d481a31482c418820c2),(167,p 0x19294916294824418820c2)] ?_
  decide +kernel

theorem step164573 : Forces 13 101 11 [3,8,0,1,0,5,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step98511 : Forces 13 101 10 [3,8,0,1,0,5,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step164569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164570⟩, True.intro⟩, step164571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164572⟩, step164573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98512 : Forces 13 101 10 [3,8,0,1,0,5,0,7,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e61e394834518820c2),(1,p 0x19314914a41324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164574 : Forces 13 101 11 [3,8,0,1,0,5,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164575 : Forces 13 101 11 [3,8,10,1,0,5,0,7,0,9,4,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step164576 : Forces 13 101 11 [3,8,0,1,10,5,0,7,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step164577 : Forces 13 101 11 [3,8,0,1,0,5,10,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step164578 : Forces 13 101 11 [3,8,0,1,0,5,0,7,10,9,4,2] [] Required := by
  refine priced 10002 [(465,p 0x1724e622414834518828c2),(233,p 0x1324e61e394834518828c2),(232,p 0x1324e61a31482c418820c2),(233,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step98513 : Forces 13 101 10 [3,8,0,1,0,5,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step164574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164575⟩, True.intro⟩, step164576⟩, True.intro⟩, step164577⟩, True.intro⟩, step164578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48171 : Forces 13 101 9 [3,8,0,1,0,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step98508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98509⟩, True.intro⟩, step98510⟩, True.intro⟩, step98511⟩, True.intro⟩, step98512⟩, step98513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48172 : Forces 13 101 9 [3,0,8,1,0,5,0,7,0,0,4,2] [] Required := by
  refine priced 10004 [(556,p 0x32c98941524e61e394818a3122082),(1111,p 0x32a92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step48173 : Forces 13 101 9 [3,0,0,1,8,5,0,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step48174 : Forces 13 101 9 [3,0,0,1,0,5,8,7,0,0,4,2] [] Required := by
  refine priced 10002 [(612,p 0x32c98940a49c4a4c4482906922082),(204,p 0x32c98940949c4a4c3c72905922082),(613,p 0xca64a503462904922082),(204,p 0xa5281084)] ?_
  decide +kernel

theorem step48175 : Forces 13 101 9 [3,0,0,1,0,5,0,7,8,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c72906922082)] ?_
  decide +kernel

theorem step48176 : Forces 13 101 9 [3,0,0,1,0,5,0,7,0,8,4,2] [] Required := by
  refine priced 10001 [(667,p 0x1931282a49cc4482906962082),(222,p 0x1929282241cc3462904922082),(444,p 0x1525282241cc3462904922082)] ?_
  decide +kernel

theorem step21055 : Forces 13 101 8 [3,0,0,1,0,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step48170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48171⟩, step48172⟩, True.intro⟩, step48173⟩, True.intro⟩, step48174⟩, True.intro⟩, step48175⟩, step48176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21056 : Forces 13 101 8 [3,0,0,1,0,5,0,0,7,0,4,2] [] Required := by
  refine priced 10003 [(65,p 0x64c524ca649cc44829069a2882),(130,p 0x64c524ca649cc4482906962082),(130,p 0x64c524ca649cc3c72906962082),(130,p 0x64c524ca649cc3c72906922082),(649,p 0x64c524aa649cc3c72905922082),(65,p 0x64c524aa649cc3462905922082),(130,p 0x64c524aa239cc3462905922082)] ?_
  decide +kernel

theorem step21057 : Forces 13 101 8 [3,0,0,1,0,5,0,0,0,7,4,2] [] Required := by
  refine priced 40 [(3,p 0x32ca641cc3c72906922082),(2,p 0x32aa241cc3c72905922082),(1,p 0x268a239cc2c529048a1082),(4,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step9601 : Forces 13 101 7 [3,0,0,1,0,5,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step21050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21051⟩, step21052⟩, True.intro⟩, step21053⟩, True.intro⟩, step21054⟩, step21055⟩, step21056⟩, step21057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3731 : Forces 13 101 6 [3,0,0,1,0,5,0,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9601
  decide +kernel

theorem step21058 : Forces 13 101 8 [3,0,0,1,0,0,5,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step48177 : Forces 13 101 9 [3,7,0,1,0,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48178 : Forces 13 101 9 [3,7,8,1,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step48179 : Forces 13 101 9 [3,7,0,1,8,0,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(220,p 0x32cb2620e4c831441882c518828c2),(110,p 0x32caa520e44831439882c518828c2),(769,p 0x32caa4a0e44831439882c518820c2),(110,p 0x32caa4a0e44731439882c518820c2),(110,p 0x2a4a52)] ?_
  decide +kernel

theorem step98514 : Forces 13 101 10 [3,7,0,1,0,8,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step98515 : Forces 13 101 10 [3,7,9,1,0,8,5,0,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98516 : Forces 13 101 10 [3,7,0,1,9,8,5,0,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251725 : Forces 13 101 12 [3,7,0,1,0,8,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251726 : Forces 13 101 12 [3,7,11,1,0,8,5,9,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step251727 : Forces 13 101 12 [3,7,0,1,11,8,5,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step251728 : Forces 13 101 12 [3,7,0,1,0,8,5,9,11,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step348115 : Forces 13 101 13 [3,7,0,1,0,8,5,9,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348116 : Forces 13 101 13 [3,7,12,1,0,8,5,9,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step348117 : Forces 13 101 13 [3,7,0,1,12,8,5,9,0,11,4,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step348118 : Forces 13 101 13 [3,7,0,1,0,8,5,9,12,11,4,2] [] Required := by
  refine priced 10001 [(714,p 0x2241482c518828c2),(715,p 0x1a294824418818c2)] ?_
  decide +kernel

theorem step251729 : Forces 13 101 12 [3,7,0,1,0,8,5,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step348115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348116⟩, True.intro⟩, step348117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164579 : Forces 13 101 11 [3,7,0,1,0,8,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step251725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251726⟩, True.intro⟩, step251727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251728⟩, step251729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98517 : Forces 13 101 10 [3,7,0,1,0,8,5,9,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step164579
  decide +kernel

theorem step98518 : Forces 13 101 10 [3,7,0,1,0,8,5,0,9,0,4,2] [] Required := by
  refine priced 10001 [(417,p 0x19314932520e25061e39482c518828c2),(208,p 0x1931492a4a0e25061e39482c518828c2),(625,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step98519 : Forces 13 101 10 [3,7,0,1,0,8,5,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step48180 : Forces 13 101 9 [3,7,0,1,0,8,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98515⟩, True.intro⟩, step98516⟩, True.intro⟩, True.intro⟩, step98517⟩, step98518⟩, step98519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98520 : Forces 13 101 10 [3,7,0,1,0,0,5,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step98521 : Forces 13 101 10 [3,7,9,1,0,0,5,8,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98522 : Forces 13 101 10 [3,7,0,1,9,0,5,8,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251730 : Forces 13 101 12 [3,7,0,1,0,9,5,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251731 : Forces 13 101 12 [3,7,11,1,0,9,5,8,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step251732 : Forces 13 101 12 [3,7,0,1,11,9,5,8,0,0,4,2] [] Required := by
  refine priced 10004 [(667,p 0x65931281893894984a4a3c718828c2),(666,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251733 : Forces 13 101 12 [3,7,0,1,0,9,5,8,11,0,4,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step348119 : Forces 13 101 13 [3,7,0,1,0,9,5,8,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348120 : Forces 13 101 13 [3,7,12,1,0,9,5,8,0,11,4,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step348121 : Forces 13 101 13 [3,7,0,1,12,9,5,8,0,11,4,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step348122 : Forces 13 101 13 [3,7,0,1,0,9,5,8,12,11,4,2] [] Required := by
  refine priced 10001 [(714,p 0x2241482c518828c2),(715,p 0x1a294824418818c2)] ?_
  decide +kernel

theorem step251734 : Forces 13 101 12 [3,7,0,1,0,9,5,8,0,11,4,2] [] Required := by
  refine splitGap ?_ step348119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348120⟩, True.intro⟩, step348121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164580 : Forces 13 101 11 [3,7,0,1,0,9,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step251730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251731⟩, True.intro⟩, step251732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251733⟩, step251734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98523 : Forces 13 101 10 [3,7,0,1,0,9,5,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step164580
  decide +kernel

theorem step98524 : Forces 13 101 10 [3,7,0,1,0,0,5,8,9,0,4,2] [] Required := by
  refine priced 10001 [(417,p 0x19314918a40a51c99e39482c518828c2),(208,p 0xc98a48a52099e39482c518828c2),(625,p 0xc98a48a52099e39482c418820c2)] ?_
  decide +kernel

theorem step98525 : Forces 13 101 10 [3,7,0,1,0,0,5,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step48181 : Forces 13 101 9 [3,7,0,1,0,0,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step98520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98521⟩, True.intro⟩, step98522⟩, step98523⟩, True.intro⟩, True.intro⟩, step98524⟩, step98525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48182 : Forces 13 101 9 [3,7,0,1,0,0,5,0,8,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x32629254a41c99e39482c518820c2)] ?_
  decide +kernel

theorem step48183 : Forces 13 101 9 [3,7,0,1,0,0,5,0,0,8,4,2] [] Required := by
  refine priced 9999 [(370,p 0x1964a41c89e39482c418820c2),(741,p 0x1954941c89e39482c418820c2),(1111,p 0x26890838f2c529020c6)] ?_
  decide +kernel

theorem step21059 : Forces 13 101 8 [3,7,0,1,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48178⟩, True.intro⟩, step48179⟩, step48180⟩, True.intro⟩, step48181⟩, step48182⟩, step48183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21060 : Forces 13 101 8 [3,0,7,1,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10004 [(198,p 0x65964c41cba2414820a31a3082),(39,p 0x65964b41c99e39481ca3162882),(237,p 0x6595ca41c89e314818a3162882),(40,p 0x6595c941c89e314818a3122082),(277,p 0x6594c941c89e314814a3122082),(39,p 0x6594c941c89a314814a3122082),(296,p 0x6554c841c89a294814a3122082),(317,p 0x32aa6420e44d14a4122082)] ?_
  decide +kernel

theorem step21061 : Forces 13 101 8 [3,0,0,1,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 9997 [(196,p 0x65964c41c990628831079a2882),(588,p 0x65964a41c89062883106962882),(196,p 0x6594c841c88e62873106962082),(589,p 0xa5281084)] ?_
  decide +kernel

theorem step21062 : Forces 13 101 8 [3,0,0,1,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x65954941c420c3c72905922082),(1428,p 0x84201084)] ?_
  decide +kernel

theorem step21063 : Forces 13 101 8 [3,0,0,1,0,0,5,7,0,0,4,2] [] Required := by
  refine priced 10003 [(725,p 0x65931281893934482907962882),(289,p 0x3299294112c52904922082),(145,p 0x18a50731848a1082),(145,p 0x63181084)] ?_
  decide +kernel

theorem step21064 : Forces 13 101 8 [3,0,0,1,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 10001 [(130,p 0x64c524c9883954c929079a3082),(519,p 0x64c524c9483933c72906962882),(520,p 0x64c52499283913c62904922082)] ?_
  decide +kernel

theorem step21065 : Forces 13 101 8 [3,0,0,1,0,0,5,0,0,7,4,2] [] Required := by
  refine priced 10002 [(286,p 0x32c9883934482906962882),(571,p 0x32a9283913c72905922082),(286,p 0x3299283913c62904922082),(571,p 0x26890838f2c529048a1082)] ?_
  decide +kernel

theorem step9602 : Forces 13 101 7 [3,0,0,1,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step21058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21059⟩, step21060⟩, True.intro⟩, step21061⟩, step21062⟩, True.intro⟩, step21063⟩, step21064⟩, step21065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3732 : Forces 13 101 6 [3,0,0,1,0,0,5,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9602
  decide +kernel

end Pure13L101
