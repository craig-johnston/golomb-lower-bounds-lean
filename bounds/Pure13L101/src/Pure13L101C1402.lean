import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39798 : Forces 13 101 9 [1,0,0,5,0,0,0,3,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d34472905962882),(1,p 0x3262924d13c62904922082),(1,p 0x629444f34529038e1882)] ?_
  decide +kernel

theorem step221617 : Forces 13 101 12 [1,8,0,5,0,0,0,3,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step221618 : Forces 13 101 12 [1,8,11,5,0,0,0,3,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step221619 : Forces 13 101 12 [1,8,0,5,11,0,0,3,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step314790 : Forces 13 101 13 [1,8,0,5,0,11,0,3,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385177 : Forces 13 101 14 [1,8,12,5,0,11,0,3,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385178 : Forces 13 101 14 [1,8,12,5,13,11,0,3,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step422674 : Forces 13 101 15 [1,8,12,5,0,11,13,3,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step422675 : Forces 13 101 15 [1,8,12,5,14,11,13,3,7,0,4,2] [] Required := by
  refine collision 1 4 4 6 25 ?_
  decide +kernel

theorem step422676 : Forces 13 101 15 [1,8,12,5,0,11,13,3,7,14,4,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step385179 : Forces 13 101 14 [1,8,12,5,0,11,13,3,7,0,4,2] [] Required := by
  refine splitGap ?_ step422674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385180 : Forces 13 101 14 [1,8,12,5,0,11,0,3,7,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step314791 : Forces 13 101 13 [1,8,12,5,0,11,0,3,7,0,4,2] [] Required := by
  refine splitGap ?_ step385177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385178⟩, True.intro⟩, step385179⟩, True.intro⟩, True.intro⟩, step385180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314792 : Forces 13 101 13 [1,8,0,5,12,11,0,3,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step385181 : Forces 13 101 14 [1,8,0,5,0,11,12,3,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385182 : Forces 13 101 14 [1,8,13,5,0,11,12,3,7,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step385183 : Forces 13 101 14 [1,8,0,5,13,11,12,3,7,0,4,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step385184 : Forces 13 101 14 [1,8,0,5,0,11,12,3,7,13,4,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step314793 : Forces 13 101 13 [1,8,0,5,0,11,12,3,7,0,4,2] [] Required := by
  refine splitGap ?_ step385181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385182⟩, True.intro⟩, step385183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314794 : Forces 13 101 13 [1,8,0,5,0,11,0,3,7,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221620 : Forces 13 101 12 [1,8,0,5,0,11,0,3,7,0,4,2] [] Required := by
  refine splitGap ?_ step314790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314791⟩, True.intro⟩, step314792⟩, True.intro⟩, step314793⟩, True.intro⟩, True.intro⟩, step314794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221621 : Forces 13 101 12 [1,8,0,5,0,0,11,3,7,0,4,2] [] Required := by
  refine priced 9997 [(238,p 0x19314918a40c51c9a6414834518828c2),(238,p 0x19314918a40c51c9a2394834518828c2),(476,p 0xc98a48c52099a31482c418820c2),(1905,p 0x34529418c6)] ?_
  decide +kernel

theorem step221622 : Forces 13 101 12 [1,8,0,5,0,0,0,3,7,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step143708 : Forces 13 101 11 [1,8,0,5,0,0,0,3,7,0,4,2] [] Required := by
  refine splitGap ?_ step221617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221618⟩, True.intro⟩, step221619⟩, step221620⟩, step221621⟩, True.intro⟩, True.intro⟩, step221622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82941 : Forces 13 101 10 [1,8,0,5,0,0,0,3,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step143708
  decide +kernel

theorem step39799 : Forces 13 101 9 [1,8,0,5,0,0,0,3,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step82941
  decide +kernel

theorem step39800 : Forces 13 101 9 [1,0,8,5,0,0,0,3,7,0,4,2] [] Required := by
  refine priced 10003 [(625,p 0x32629231482a9a2394818a3162882),(347,p 0x32629231482699a314818a3162882),(70,p 0x32629231482699a314814a3122082),(625,p 0x1118c60a1082),(277,p 0x18c60a1082)] ?_
  decide +kernel

theorem step39801 : Forces 13 101 9 [1,0,0,5,8,0,0,3,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step39802 : Forces 13 101 9 [1,0,0,5,0,8,0,3,7,0,4,2] [] Required := by
  refine priced 9998 [(204,p 0x32629231482e49cc4c82906962882),(408,p 0x32629231482a49cc4482906962882),(408,p 0x32629231482649cc3c62905922082),(1021,p 0x38a1082),(306,p 0xa1082)] ?_
  decide +kernel

theorem step39803 : Forces 13 101 9 [1,0,0,5,0,0,8,3,7,0,4,2] [] Required := by
  refine priced 9999 [(417,p 0x326292314818a3934c82907962882),(416,p 0x326292314818a3934472905962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step39804 : Forces 13 101 9 [1,0,0,5,0,0,0,3,7,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step17962 : Forces 13 101 8 [1,0,0,5,0,0,0,3,7,0,4,2] [] Required := by
  refine splitGap ?_ step39798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39799⟩, step39800⟩, True.intro⟩, step39801⟩, step39802⟩, step39803⟩, True.intro⟩, True.intro⟩, step39804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39805 : Forces 13 101 9 [1,0,0,5,0,0,0,3,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step143709 : Forces 13 101 11 [1,8,0,5,0,0,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step143710 : Forces 13 101 11 [1,8,10,5,0,0,0,3,0,7,4,2] [] Required := by
  refine priced 9999 [(294,p 0xc98941544d18a40a51852882942),(294,p 0x1931282289a2948),(2353,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step314795 : Forces 13 101 13 [1,8,0,5,10,0,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step314796 : Forces 13 101 13 [1,8,12,5,10,0,0,3,0,7,4,2] [] Required := by
  refine priced 8 [(1,p 0xc9894114463143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step422677 : Forces 13 101 15 [1,8,0,5,10,12,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422678 : Forces 13 101 15 [1,8,14,5,10,12,0,3,0,7,4,2] [] Required := by
  refine collision 1 3 4 6 22 ?_
  decide +kernel

theorem step447810 : Forces 13 101 17 [1,8,0,5,10,12,14,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447811 : Forces 13 101 17 [1,8,16,5,10,12,14,3,0,7,4,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step447812 : Forces 13 101 17 [1,8,0,5,10,12,14,3,16,7,4,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step440456 : Forces 13 101 16 [1,8,0,5,10,12,14,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422679 : Forces 13 101 15 [1,8,0,5,10,12,14,3,0,7,4,2] [] Required := by
  refine advance 3 5 ?_ step440456
  decide +kernel

theorem step422680 : Forces 13 101 15 [1,8,0,5,10,12,0,3,14,7,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step385185 : Forces 13 101 14 [1,8,0,5,10,12,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422679⟩, True.intro⟩, step422680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314797 : Forces 13 101 13 [1,8,0,5,10,12,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385185
  decide +kernel

theorem step314798 : Forces 13 101 13 [1,8,0,5,10,0,12,3,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step314799 : Forces 13 101 13 [1,8,0,5,10,0,0,3,12,7,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step221623 : Forces 13 101 12 [1,8,0,5,10,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step314795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314796⟩, True.intro⟩, True.intro⟩, step314797⟩, step314798⟩, True.intro⟩, step314799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143711 : Forces 13 101 11 [1,8,0,5,10,0,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221623
  decide +kernel

theorem step314800 : Forces 13 101 13 [1,8,0,5,0,10,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422681 : Forces 13 101 15 [1,8,12,5,0,10,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422682 : Forces 13 101 15 [1,8,12,5,14,10,0,3,0,7,4,2] [] Required := by
  refine priced 7 [(1,p 0x192d282241cc)] ?_
  decide +kernel

theorem step422683 : Forces 13 101 15 [1,8,12,5,0,10,14,3,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step422684 : Forces 13 101 15 [1,8,12,5,0,10,0,3,14,7,4,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step385186 : Forces 13 101 14 [1,8,12,5,0,10,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422682⟩, True.intro⟩, step422683⟩, True.intro⟩, step422684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314801 : Forces 13 101 13 [1,8,12,5,0,10,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385186
  decide +kernel

theorem step422685 : Forces 13 101 15 [1,8,0,5,12,10,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step422686 : Forces 13 101 15 [1,8,14,5,12,10,0,3,0,7,4,2] [] Required := by
  refine collision 1 3 4 6 22 ?_
  decide +kernel

theorem step422687 : Forces 13 101 15 [1,8,0,5,12,10,14,3,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step422688 : Forces 13 101 15 [1,8,0,5,12,10,0,3,14,7,4,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step385187 : Forces 13 101 14 [1,8,0,5,12,10,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422687⟩, True.intro⟩, step422688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314802 : Forces 13 101 13 [1,8,0,5,12,10,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385187
  decide +kernel

theorem step422689 : Forces 13 101 15 [1,8,0,5,0,10,12,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422690 : Forces 13 101 15 [1,8,14,5,0,10,12,3,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step447813 : Forces 13 101 17 [1,8,0,5,14,10,12,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447814 : Forces 13 101 17 [1,8,16,5,14,10,12,3,0,7,4,2] [] Required := by
  refine collision 0 3 5 8 25 ?_
  decide +kernel

theorem step447815 : Forces 13 101 17 [1,8,0,5,14,10,12,3,16,7,4,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step440457 : Forces 13 101 16 [1,8,0,5,14,10,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422691 : Forces 13 101 15 [1,8,0,5,14,10,12,3,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step440457
  decide +kernel

theorem step422692 : Forces 13 101 15 [1,8,0,5,0,10,12,3,14,7,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step385188 : Forces 13 101 14 [1,8,0,5,0,10,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422690⟩, True.intro⟩, step422691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314803 : Forces 13 101 13 [1,8,0,5,0,10,12,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385188
  decide +kernel

theorem step314804 : Forces 13 101 13 [1,8,0,5,0,10,0,3,12,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221624 : Forces 13 101 12 [1,8,0,5,0,10,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step314800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314801⟩, True.intro⟩, step314802⟩, True.intro⟩, step314803⟩, True.intro⟩, step314804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143712 : Forces 13 101 11 [1,8,0,5,0,10,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221624
  decide +kernel

theorem step143713 : Forces 13 101 11 [1,8,0,5,0,0,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143714 : Forces 13 101 11 [1,8,0,5,0,0,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82942 : Forces 13 101 10 [1,8,0,5,0,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143710⟩, True.intro⟩, step143711⟩, step143712⟩, step143713⟩, True.intro⟩, step143714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39806 : Forces 13 101 9 [1,8,0,5,0,0,0,3,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step82942
  decide +kernel

theorem step39807 : Forces 13 101 9 [1,0,8,5,0,0,0,3,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step39808 : Forces 13 101 9 [1,0,0,5,8,0,0,3,0,7,4,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step82943 : Forces 13 101 10 [1,0,0,5,0,8,0,3,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step314805 : Forces 13 101 13 [1,9,0,5,0,8,0,3,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step422693 : Forces 13 101 15 [1,9,12,5,0,8,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step422694 : Forces 13 101 15 [1,9,12,5,14,8,0,3,0,7,4,2] [] Required := by
  refine collision 0 3 4 6 22 ?_
  decide +kernel

theorem step422695 : Forces 13 101 15 [1,9,12,5,0,8,14,3,0,7,4,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step422696 : Forces 13 101 15 [1,9,12,5,0,8,0,3,14,7,4,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step385189 : Forces 13 101 14 [1,9,12,5,0,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422694⟩, True.intro⟩, step422695⟩, True.intro⟩, step422696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314806 : Forces 13 101 13 [1,9,12,5,0,8,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385189
  decide +kernel

theorem step422697 : Forces 13 101 15 [1,9,0,5,12,8,0,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step440458 : Forces 13 101 16 [1,9,14,5,12,8,0,3,0,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step440459 : Forces 13 101 16 [1,9,14,5,12,8,15,3,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 23 ?_
  decide +kernel

theorem step440460 : Forces 13 101 16 [1,9,14,5,12,8,0,3,15,7,4,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step422698 : Forces 13 101 15 [1,9,14,5,12,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step440458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440459⟩, True.intro⟩, step440460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422699 : Forces 13 101 15 [1,9,0,5,12,8,14,3,0,7,4,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step422700 : Forces 13 101 15 [1,9,0,5,12,8,0,3,14,7,4,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step385190 : Forces 13 101 14 [1,9,0,5,12,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422699⟩, True.intro⟩, step422700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314807 : Forces 13 101 13 [1,9,0,5,12,8,0,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385190
  decide +kernel

theorem step422701 : Forces 13 101 15 [1,9,0,5,0,8,12,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422702 : Forces 13 101 15 [1,9,14,5,0,8,12,3,0,7,4,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step447816 : Forces 13 101 17 [1,9,0,5,14,8,12,3,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450121 : Forces 13 101 18 [1,9,16,5,14,8,12,3,0,7,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450122 : Forces 13 101 18 [1,9,16,5,14,8,12,3,17,7,4,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step447817 : Forces 13 101 17 [1,9,16,5,14,8,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step450121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447818 : Forces 13 101 17 [1,9,0,5,14,8,12,3,16,7,4,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step440461 : Forces 13 101 16 [1,9,0,5,14,8,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step447816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422703 : Forces 13 101 15 [1,9,0,5,14,8,12,3,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step440461
  decide +kernel

theorem step422704 : Forces 13 101 15 [1,9,0,5,0,8,12,3,14,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step385191 : Forces 13 101 14 [1,9,0,5,0,8,12,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422702⟩, True.intro⟩, step422703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314808 : Forces 13 101 13 [1,9,0,5,0,8,12,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385191
  decide +kernel

theorem step314809 : Forces 13 101 13 [1,9,0,5,0,8,0,3,12,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221625 : Forces 13 101 12 [1,9,0,5,0,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step314805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314806⟩, True.intro⟩, step314807⟩, True.intro⟩, step314808⟩, True.intro⟩, step314809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143715 : Forces 13 101 11 [1,9,0,5,0,8,0,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221625
  decide +kernel

theorem step82944 : Forces 13 101 10 [1,9,0,5,0,8,0,3,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step143715
  decide +kernel

theorem step143716 : Forces 13 101 11 [1,0,9,5,0,8,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143717 : Forces 13 101 11 [1,10,9,5,0,8,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143718 : Forces 13 101 11 [1,0,9,5,10,8,0,3,0,7,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143719 : Forces 13 101 11 [1,0,9,5,0,8,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143720 : Forces 13 101 11 [1,0,9,5,0,8,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82945 : Forces 13 101 10 [1,0,9,5,0,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143717⟩, True.intro⟩, True.intro⟩, step143718⟩, True.intro⟩, step143719⟩, True.intro⟩, step143720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82946 : Forces 13 101 10 [1,0,0,5,9,8,0,3,0,7,4,2] [] Required := by
  refine priced 40 [(1,p 0xc98941924e61072883906962882),(3,p 0xc98941320e61072883906962882),(4,p 0xa1082)] ?_
  decide +kernel

theorem step82947 : Forces 13 101 10 [1,0,0,5,0,8,9,3,0,7,4,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c4a4c4482906962882),(1333,p 0x12948529448a1082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step82948 : Forces 13 101 10 [1,0,0,5,0,8,0,3,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39809 : Forces 13 101 9 [1,0,0,5,0,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step82943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82944⟩, step82945⟩, True.intro⟩, step82946⟩, True.intro⟩, step82947⟩, True.intro⟩, step82948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39810 : Forces 13 101 9 [1,0,0,5,0,0,8,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39811 : Forces 13 101 9 [1,0,0,5,0,0,0,3,8,7,4,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17963 : Forces 13 101 8 [1,0,0,5,0,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step39805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39806⟩, step39807⟩, True.intro⟩, step39808⟩, step39809⟩, step39810⟩, True.intro⟩, step39811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17964 : Forces 13 101 8 [1,0,0,0,5,0,0,3,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

end Pure13L101
