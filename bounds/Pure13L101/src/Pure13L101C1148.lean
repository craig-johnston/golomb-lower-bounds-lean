import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35831 : Forces 13 101 9 [1,0,4,0,3,6,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step35832 : Forces 13 101 9 [1,8,4,0,3,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step35833 : Forces 13 101 9 [1,0,4,8,3,6,0,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step136075 : Forces 13 101 11 [1,0,4,0,3,6,8,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step136076 : Forces 13 101 11 [1,10,4,0,3,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step136077 : Forces 13 101 11 [1,0,4,10,3,6,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step136078 : Forces 13 101 11 [1,0,4,0,3,6,8,10,0,0,5,2] [] Required := by
  refine priced 10001 [(288,p 0x1964c4a0624e312618929320831e3882),(136,p 0x1964b4a04a4e25261292911c831a3082),(1243,p 0xca64a5014840e1882),(106,p 0x25290a1082)] ?_
  decide +kernel

theorem step212906 : Forces 13 101 12 [1,0,4,0,3,6,8,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step212907 : Forces 13 101 12 [1,11,4,0,3,6,8,0,10,0,5,2] [] Required := by
  refine priced 4999 [(357,p 0xc98a495250712830841478e41862083102),(2143,p 0xa5284210),(357,p 0x5294)] ?_
  decide +kernel

theorem step212908 : Forces 13 101 12 [1,0,4,11,3,6,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step212909 : Forces 13 101 12 [1,0,4,0,3,6,8,11,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520628e314618a29120831e3882)] ?_
  decide +kernel

theorem step212910 : Forces 13 101 12 [1,0,4,0,3,6,8,0,10,11,5,2] [] Required := by
  refine priced 10001 [(312,p 0x2a4a0e210610828d18830e1882),(1251,p 0x13210710830d14830e1882),(937,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step136079 : Forces 13 101 11 [1,0,4,0,3,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step212906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212907⟩, True.intro⟩, step212908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212909⟩, True.intro⟩, step212910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136080 : Forces 13 101 11 [1,0,4,0,3,6,8,0,0,10,5,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step76036 : Forces 13 101 10 [1,0,4,0,3,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step136075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136076⟩, True.intro⟩, step136077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136078⟩, step136079⟩, step136080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35834 : Forces 13 101 9 [1,0,4,0,3,6,8,0,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step76036
  decide +kernel

theorem step136081 : Forces 13 101 11 [1,0,4,0,3,6,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step305681 : Forces 13 101 13 [1,10,4,0,3,6,0,8,0,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step305682 : Forces 13 101 13 [1,10,4,12,3,6,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step378533 : Forces 13 101 14 [1,10,4,0,3,6,12,8,0,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step378534 : Forces 13 101 14 [1,10,4,13,3,6,12,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 8 20 ?_
  decide +kernel

theorem step378535 : Forces 13 101 14 [1,10,4,0,3,6,12,8,13,0,5,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step378536 : Forces 13 101 14 [1,10,4,0,3,6,12,8,0,13,5,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step305683 : Forces 13 101 13 [1,10,4,0,3,6,12,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step378533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378535⟩, step378536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378537 : Forces 13 101 14 [1,10,4,0,3,6,0,8,12,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378538 : Forces 13 101 14 [1,10,4,13,3,6,0,8,12,0,5,2] [] Required := by
  refine collision 2 5 7 9 20 ?_
  decide +kernel

theorem step378539 : Forces 13 101 14 [1,10,4,0,3,6,13,8,12,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a40a51c78e41862083102),(2857,p 0x5294)] ?_
  decide +kernel

theorem step378540 : Forces 13 101 14 [1,10,4,0,3,6,0,8,12,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step305684 : Forces 13 101 13 [1,10,4,0,3,6,0,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step378537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378538⟩, True.intro⟩, True.intro⟩, step378539⟩, True.intro⟩, True.intro⟩, step378540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378541 : Forces 13 101 14 [1,10,4,0,3,6,0,8,0,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378542 : Forces 13 101 14 [1,10,4,13,3,6,0,8,0,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step378543 : Forces 13 101 14 [1,10,4,0,3,6,13,8,0,12,5,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step446860 : Forces 13 101 17 [1,10,4,0,3,6,0,8,13,12,5,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446861 : Forces 13 101 17 [1,10,4,16,3,6,0,8,13,12,5,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446862 : Forces 13 101 17 [1,10,4,0,3,6,16,8,13,12,5,2] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step438862 : Forces 13 101 16 [1,10,4,0,3,6,0,8,13,12,5,2] [] Required := by
  refine splitGap ?_ step446860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446861⟩, True.intro⟩, True.intro⟩, step446862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419168 : Forces 13 101 15 [1,10,4,0,3,6,0,8,13,12,5,2] [] Required := by
  refine advance 0 3 ?_ step438862
  decide +kernel

theorem step378544 : Forces 13 101 14 [1,10,4,0,3,6,0,8,13,12,5,2] [] Required := by
  refine advance 1 3 ?_ step419168
  decide +kernel

theorem step305685 : Forces 13 101 13 [1,10,4,0,3,6,0,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step378541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378542⟩, True.intro⟩, True.intro⟩, step378543⟩, True.intro⟩, step378544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212911 : Forces 13 101 12 [1,10,4,0,3,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step305681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305682⟩, True.intro⟩, True.intro⟩, step305683⟩, True.intro⟩, step305684⟩, step305685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136082 : Forces 13 101 11 [1,10,4,0,3,6,0,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step212911
  decide +kernel

theorem step136083 : Forces 13 101 11 [1,0,4,10,3,6,0,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step136084 : Forces 13 101 11 [1,0,4,0,3,6,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0x1964c4a0524e25261292911c831a3082),(357,p 0x1964c4a0524e252612928f1c83162882),(1310,p 0x32a92940b10830e1882),(357,p 0x25290a1082)] ?_
  decide +kernel

theorem step212912 : Forces 13 101 12 [1,0,4,0,3,6,0,8,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step378545 : Forces 13 101 14 [1,11,4,0,3,6,0,8,10,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378546 : Forces 13 101 14 [1,11,4,13,3,6,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step419169 : Forces 13 101 15 [1,11,4,0,3,6,13,8,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419170 : Forces 13 101 15 [1,11,4,14,3,6,13,8,10,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step419171 : Forces 13 101 15 [1,11,4,0,3,6,13,8,10,14,5,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step378547 : Forces 13 101 14 [1,11,4,0,3,6,13,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step419169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378548 : Forces 13 101 14 [1,11,4,0,3,6,0,8,10,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step305686 : Forces 13 101 13 [1,11,4,0,3,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step378545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378546⟩, True.intro⟩, True.intro⟩, step378547⟩, True.intro⟩, True.intro⟩, step378548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212913 : Forces 13 101 12 [1,11,4,0,3,6,0,8,10,0,5,2] [] Required := by
  refine advance 0 2 ?_ step305686
  decide +kernel

theorem step212914 : Forces 13 101 12 [1,0,4,11,3,6,0,8,10,0,5,2] [] Required := by
  refine collision 2 5 7 9 18 ?_
  decide +kernel

theorem step212915 : Forces 13 101 12 [1,0,4,0,3,6,11,8,10,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x326292314814a38f1883162882),(370,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step212916 : Forces 13 101 12 [1,0,4,0,3,6,0,8,10,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step136085 : Forces 13 101 11 [1,0,4,0,3,6,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step212912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212913⟩, True.intro⟩, step212914⟩, True.intro⟩, True.intro⟩, step212915⟩, True.intro⟩, True.intro⟩, step212916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212917 : Forces 13 101 12 [1,0,4,0,3,6,0,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step212918 : Forces 13 101 12 [1,11,4,0,3,6,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212919 : Forces 13 101 12 [1,0,4,11,3,6,0,8,0,10,5,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step212920 : Forces 13 101 12 [1,0,4,0,3,6,11,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step212921 : Forces 13 101 12 [1,0,4,0,3,6,0,8,11,10,5,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step136086 : Forces 13 101 11 [1,0,4,0,3,6,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step212917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212918⟩, True.intro⟩, step212919⟩, True.intro⟩, True.intro⟩, step212920⟩, True.intro⟩, step212921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76037 : Forces 13 101 10 [1,0,4,0,3,6,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step136081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136082⟩, True.intro⟩, step136083⟩, True.intro⟩, True.intro⟩, step136084⟩, True.intro⟩, step136085⟩, step136086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35835 : Forces 13 101 9 [1,0,4,0,3,6,0,8,0,0,5,2] [] Required := by
  refine advance 4 6 ?_ step76037
  decide +kernel

theorem step136087 : Forces 13 101 11 [1,0,4,0,3,6,0,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step305687 : Forces 13 101 13 [1,10,4,0,3,6,0,0,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step305688 : Forces 13 101 13 [1,10,4,12,3,6,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step378549 : Forces 13 101 14 [1,10,4,0,3,6,12,0,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378550 : Forces 13 101 14 [1,10,4,13,3,6,12,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step378551 : Forces 13 101 14 [1,10,4,0,3,6,12,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step378552 : Forces 13 101 14 [1,10,4,0,3,6,12,0,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step305689 : Forces 13 101 13 [1,10,4,0,3,6,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step378549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378551⟩, True.intro⟩, step378552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378553 : Forces 13 101 14 [1,10,4,0,3,6,0,12,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378554 : Forces 13 101 14 [1,10,4,13,3,6,0,12,8,0,5,2] [] Required := by
  refine collision 2 5 7 9 20 ?_
  decide +kernel

theorem step378555 : Forces 13 101 14 [1,10,4,0,3,6,13,12,8,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a40a51c78e41862083102),(2857,p 0x5294)] ?_
  decide +kernel

theorem step378556 : Forces 13 101 14 [1,10,4,0,3,6,0,12,8,13,5,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step305690 : Forces 13 101 13 [1,10,4,0,3,6,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step378553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378554⟩, True.intro⟩, True.intro⟩, step378555⟩, True.intro⟩, True.intro⟩, step378556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305691 : Forces 13 101 13 [1,10,4,0,3,6,0,0,8,12,5,2] [] Required := by
  refine priced 5 [(1,p 0x9a239cc1ce51a2906),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step212922 : Forces 13 101 12 [1,10,4,0,3,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step305687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305688⟩, True.intro⟩, True.intro⟩, step305689⟩, step305690⟩, True.intro⟩, step305691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136088 : Forces 13 101 11 [1,10,4,0,3,6,0,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step212922
  decide +kernel

theorem step136089 : Forces 13 101 11 [1,0,4,10,3,6,0,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step212923 : Forces 13 101 12 [1,0,4,0,3,6,10,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step212924 : Forces 13 101 12 [1,11,4,0,3,6,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step212925 : Forces 13 101 12 [1,0,4,11,3,6,10,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step212926 : Forces 13 101 12 [1,0,4,0,3,6,10,11,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step212927 : Forces 13 101 12 [1,0,4,0,3,6,10,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step136090 : Forces 13 101 11 [1,0,4,0,3,6,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step212923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212924⟩, True.intro⟩, step212925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212926⟩, True.intro⟩, step212927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212928 : Forces 13 101 12 [1,0,4,0,3,6,0,10,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step378557 : Forces 13 101 14 [1,11,4,0,3,6,0,10,8,0,5,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378558 : Forces 13 101 14 [1,11,4,13,3,6,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step419172 : Forces 13 101 15 [1,11,4,0,3,6,13,10,8,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419173 : Forces 13 101 15 [1,11,4,14,3,6,13,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step419174 : Forces 13 101 15 [1,11,4,0,3,6,13,10,8,14,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step378559 : Forces 13 101 14 [1,11,4,0,3,6,13,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step419172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378560 : Forces 13 101 14 [1,11,4,0,3,6,0,10,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step305692 : Forces 13 101 13 [1,11,4,0,3,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step378557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378558⟩, True.intro⟩, True.intro⟩, step378559⟩, True.intro⟩, True.intro⟩, step378560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212929 : Forces 13 101 12 [1,11,4,0,3,6,0,10,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step305692
  decide +kernel

theorem step212930 : Forces 13 101 12 [1,0,4,11,3,6,0,10,8,0,5,2] [] Required := by
  refine collision 2 5 7 9 18 ?_
  decide +kernel

theorem step212931 : Forces 13 101 12 [1,0,4,0,3,6,11,10,8,0,5,2] [] Required := by
  refine priced 10001 [(741,p 0x326292314814a38f1883162882),(370,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step212932 : Forces 13 101 12 [1,0,4,0,3,6,0,10,8,11,5,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step136091 : Forces 13 101 11 [1,0,4,0,3,6,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step212928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212929⟩, True.intro⟩, step212930⟩, True.intro⟩, True.intro⟩, step212931⟩, True.intro⟩, True.intro⟩, step212932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136092 : Forces 13 101 11 [1,0,4,0,3,6,0,0,8,10,5,2] [] Required := by
  refine priced 10000 [(833,p 0x4d11ce60e728d18830e1882),(1667,p 0x4d11ce60e728b10830e1882)] ?_
  decide +kernel

theorem step76038 : Forces 13 101 10 [1,0,4,0,3,6,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step136087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136088⟩, True.intro⟩, step136089⟩, True.intro⟩, True.intro⟩, step136090⟩, step136091⟩, True.intro⟩, step136092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35836 : Forces 13 101 9 [1,0,4,0,3,6,0,0,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step76038
  decide +kernel

theorem step136093 : Forces 13 101 11 [1,0,4,0,3,6,0,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step136094 : Forces 13 101 11 [1,10,4,0,3,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step136095 : Forces 13 101 11 [1,0,4,10,3,6,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step136096 : Forces 13 101 11 [1,0,4,0,3,6,10,0,0,8,5,2] [] Required := by
  refine priced 10000 [(333,p 0xcaa420e210610828d1883122082),(1334,p 0x653210710830b14830e1882),(666,p 0x551210710830b10830e1882)] ?_
  decide +kernel

theorem step212933 : Forces 13 101 12 [1,0,4,0,3,6,0,10,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step212934 : Forces 13 101 12 [1,11,4,0,3,6,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step212935 : Forces 13 101 12 [1,0,4,11,3,6,0,10,0,8,5,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step212936 : Forces 13 101 12 [1,0,4,0,3,6,11,10,0,8,5,2] [] Required := by
  refine priced 10000 [(213,p 0x19292812938d18830e1882),(1276,p 0xc92940d18830e1882),(213,p 0xc92940d14830e1882),(1064,p 0x25290e1082)] ?_
  decide +kernel

theorem step212937 : Forces 13 101 12 [1,0,4,0,3,6,0,10,11,8,5,2] [] Required := by
  refine priced 10003 [(714,p 0x1320e610728d1883122082),(715,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step136097 : Forces 13 101 11 [1,0,4,0,3,6,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step212933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212934⟩, True.intro⟩, step212935⟩, True.intro⟩, True.intro⟩, step212936⟩, True.intro⟩, step212937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136098 : Forces 13 101 11 [1,0,4,0,3,6,0,0,10,8,5,2] [] Required := by
  refine priced 10000 [(833,p 0x4d11ce60e728d18830e1882),(1667,p 0x4d11ce60e728b10830e1882)] ?_
  decide +kernel

theorem step76039 : Forces 13 101 10 [1,0,4,0,3,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step136093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136094⟩, True.intro⟩, step136095⟩, True.intro⟩, True.intro⟩, step136096⟩, step136097⟩, step136098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35837 : Forces 13 101 9 [1,0,4,0,3,6,0,0,0,8,5,2] [] Required := by
  refine advance 4 6 ?_ step76039
  decide +kernel

theorem step16011 : Forces 13 101 8 [1,0,4,0,3,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step35831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35832⟩, True.intro⟩, step35833⟩, True.intro⟩, True.intro⟩, step35834⟩, step35835⟩, step35836⟩, step35837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7337 : Forces 13 101 7 [1,0,4,0,3,6,0,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16011
  decide +kernel

theorem step35838 : Forces 13 101 9 [1,0,4,0,3,0,6,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step136099 : Forces 13 101 11 [1,8,4,0,3,0,6,0,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step136100 : Forces 13 101 11 [1,8,4,10,3,0,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step136101 : Forces 13 101 11 [1,8,4,0,3,10,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step212938 : Forces 13 101 12 [1,8,4,0,3,0,6,10,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212939 : Forces 13 101 12 [1,8,4,11,3,0,6,10,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step212940 : Forces 13 101 12 [1,8,4,0,3,11,6,10,0,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x5494a42908),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step419175 : Forces 13 101 15 [1,8,4,0,3,0,6,10,11,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419176 : Forces 13 101 15 [1,8,4,14,3,0,6,10,11,0,5,2] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step438863 : Forces 13 101 16 [1,8,4,0,3,14,6,10,11,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438864 : Forces 13 101 16 [1,8,4,15,3,14,6,10,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step438865 : Forces 13 101 16 [1,8,4,0,3,14,6,10,11,15,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step419177 : Forces 13 101 15 [1,8,4,0,3,14,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step438863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419178 : Forces 13 101 15 [1,8,4,0,3,0,6,10,11,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step378561 : Forces 13 101 14 [1,8,4,0,3,0,6,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step419175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419176⟩, True.intro⟩, step419177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305693 : Forces 13 101 13 [1,8,4,0,3,0,6,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378561
  decide +kernel

theorem step212941 : Forces 13 101 12 [1,8,4,0,3,0,6,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305693
  decide +kernel

theorem step212942 : Forces 13 101 12 [1,8,4,0,3,0,6,10,0,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step136102 : Forces 13 101 11 [1,8,4,0,3,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step212938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212939⟩, True.intro⟩, step212940⟩, True.intro⟩, True.intro⟩, step212941⟩, step212942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212943 : Forces 13 101 12 [1,8,4,0,3,0,6,0,10,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212944 : Forces 13 101 12 [1,8,4,11,3,0,6,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step438866 : Forces 13 101 16 [1,8,4,0,3,11,6,0,10,0,5,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438867 : Forces 13 101 16 [1,8,4,15,3,11,6,0,10,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step446863 : Forces 13 101 17 [1,8,4,0,3,11,6,15,10,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446864 : Forces 13 101 17 [1,8,4,16,3,11,6,15,10,0,5,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step446865 : Forces 13 101 17 [1,8,4,0,3,11,6,15,10,16,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step438868 : Forces 13 101 16 [1,8,4,0,3,11,6,15,10,0,5,2] [] Required := by
  refine splitGap ?_ step446863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438869 : Forces 13 101 16 [1,8,4,0,3,11,6,0,10,15,5,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step419179 : Forces 13 101 15 [1,8,4,0,3,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step438866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438868⟩, True.intro⟩, step438869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378562 : Forces 13 101 14 [1,8,4,0,3,11,6,0,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step419179
  decide +kernel

theorem step305694 : Forces 13 101 13 [1,8,4,0,3,11,6,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378562
  decide +kernel

theorem step212945 : Forces 13 101 12 [1,8,4,0,3,11,6,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305694
  decide +kernel

theorem step419180 : Forces 13 101 15 [1,8,4,0,3,0,6,11,10,0,5,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step419181 : Forces 13 101 15 [1,8,4,14,3,0,6,11,10,0,5,2] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step419182 : Forces 13 101 15 [1,8,4,0,3,14,6,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step419183 : Forces 13 101 15 [1,8,4,0,3,0,6,11,10,14,5,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step378563 : Forces 13 101 14 [1,8,4,0,3,0,6,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step419180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419181⟩, True.intro⟩, step419182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305695 : Forces 13 101 13 [1,8,4,0,3,0,6,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step378563
  decide +kernel

theorem step212946 : Forces 13 101 12 [1,8,4,0,3,0,6,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step305695
  decide +kernel

theorem step212947 : Forces 13 101 12 [1,8,4,0,3,0,6,0,10,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step136103 : Forces 13 101 11 [1,8,4,0,3,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step212943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212944⟩, True.intro⟩, step212945⟩, True.intro⟩, step212946⟩, True.intro⟩, step212947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212948 : Forces 13 101 12 [1,8,4,0,3,0,6,0,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step212949 : Forces 13 101 12 [1,8,4,11,3,0,6,0,0,10,5,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step212950 : Forces 13 101 12 [1,8,4,0,3,11,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step212951 : Forces 13 101 12 [1,8,4,0,3,0,6,11,0,10,5,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step212952 : Forces 13 101 12 [1,8,4,0,3,0,6,0,11,10,5,2] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906),(1,p 0x4210)] ?_
  decide +kernel

theorem step136104 : Forces 13 101 11 [1,8,4,0,3,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step212948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212949⟩, True.intro⟩, step212950⟩, True.intro⟩, step212951⟩, step212952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76040 : Forces 13 101 10 [1,8,4,0,3,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step136099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136100⟩, True.intro⟩, step136101⟩, True.intro⟩, step136102⟩, step136103⟩, step136104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35839 : Forces 13 101 9 [1,8,4,0,3,0,6,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step76040
  decide +kernel

theorem step35840 : Forces 13 101 9 [1,0,4,8,3,0,6,0,0,0,5,2] [] Required := by
  refine priced 100 [(3,p 0x32cb2620e4c8314418820c31a3082),(1,p 0x32cb2620e44831439881cc3162882),(4,p 0x19655250722398a18c4162882),(2,p 0x19653250722398a18c4122082),(3,p 0xcaa990838f18c5122082)] ?_
  decide +kernel

theorem step76041 : Forces 13 101 10 [1,0,4,0,3,8,6,0,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step76042 : Forces 13 101 10 [1,9,4,0,3,8,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step76043 : Forces 13 101 10 [1,0,4,9,3,8,6,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step76044 : Forces 13 101 10 [1,0,4,0,3,8,6,9,0,0,5,2] [] Required := by
  refine priced 10001 [(173,p 0x1964c4a0624e31261892932483224082),(22,p 0x1964c4a0624e29261492932483224082),(173,p 0x1964c4a0624e292614929320831a3082),(1385,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step136105 : Forces 13 101 11 [1,0,4,0,3,8,6,0,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136106 : Forces 13 101 11 [1,10,4,0,3,8,6,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step136107 : Forces 13 101 11 [1,0,4,10,3,8,6,0,9,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step136108 : Forces 13 101 11 [1,0,4,0,3,8,6,10,9,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0x326292314814a3911c831a3082),(357,p 0x326292314814a38f1c83162882),(1310,p 0xc94a48b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step136109 : Forces 13 101 11 [1,0,4,0,3,8,6,0,9,10,5,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step76045 : Forces 13 101 10 [1,0,4,0,3,8,6,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step136105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136106⟩, True.intro⟩, step136107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136108⟩, True.intro⟩, step136109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76046 : Forces 13 101 10 [1,0,4,0,3,8,6,0,0,9,5,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step35841 : Forces 13 101 9 [1,0,4,0,3,8,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step76041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76042⟩, True.intro⟩, step76043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step76044⟩, step76045⟩, step76046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76047 : Forces 13 101 10 [1,0,4,0,3,0,6,8,0,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step76048 : Forces 13 101 10 [1,9,4,0,3,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step76049 : Forces 13 101 10 [1,0,4,9,3,0,6,8,0,0,5,2] [] Required := by
  refine priced 10002 [(313,p 0x1964c4a05a4e44831439881cc3162882),(187,p 0x1964a4a04a4e44831439881cc3162882),(313,p 0x1964a4a04a4e448314398818c3162882),(437,p 0xcb2525025271e398a18c4162882)] ?_
  decide +kernel

theorem step76050 : Forces 13 101 10 [1,0,4,0,3,9,6,8,0,0,5,2] [] Required := by
  refine priced 10001 [(173,p 0x1964c4a0624e31261892932483224082),(22,p 0x1964c4a0624e29261492932483224082),(173,p 0x1964c4a0624e292614929320831a3082),(1385,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step136110 : Forces 13 101 11 [1,0,4,0,3,0,6,8,9,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step136111 : Forces 13 101 11 [1,10,4,0,3,0,6,8,9,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step136112 : Forces 13 101 11 [1,0,4,10,3,0,6,8,9,0,5,2] [] Required := by
  refine collision 2 5 7 9 17 ?_
  decide +kernel

theorem step136113 : Forces 13 101 11 [1,0,4,0,3,10,6,8,9,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0x326292314814a3911c831a3082),(357,p 0x326292314814a38f1c83162882),(1310,p 0xc94a48b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step136114 : Forces 13 101 11 [1,0,4,0,3,0,6,8,9,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step76051 : Forces 13 101 10 [1,0,4,0,3,0,6,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step136110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136111⟩, True.intro⟩, step136112⟩, True.intro⟩, step136113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76052 : Forces 13 101 10 [1,0,4,0,3,0,6,8,0,9,5,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step35842 : Forces 13 101 9 [1,0,4,0,3,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step76047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76048⟩, True.intro⟩, step76049⟩, True.intro⟩, step76050⟩, True.intro⟩, True.intro⟩, step76051⟩, step76052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76053 : Forces 13 101 10 [1,0,4,0,3,0,6,0,8,0,5,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step212953 : Forces 13 101 12 [1,9,4,0,3,0,6,0,8,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212954 : Forces 13 101 12 [1,9,4,11,3,0,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212955 : Forces 13 101 12 [1,9,4,0,3,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305696 : Forces 13 101 13 [1,9,4,0,3,0,6,11,8,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305697 : Forces 13 101 13 [1,9,4,12,3,0,6,11,8,0,5,2] [] Required := by
  refine collision 2 5 7 9 19 ?_
  decide +kernel

theorem step446866 : Forces 13 101 17 [1,9,4,0,3,12,6,11,8,0,5,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446867 : Forces 13 101 17 [1,9,4,16,3,12,6,11,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step446868 : Forces 13 101 17 [1,9,4,0,3,12,6,11,8,16,5,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step438870 : Forces 13 101 16 [1,9,4,0,3,12,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step446866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419184 : Forces 13 101 15 [1,9,4,0,3,12,6,11,8,0,5,2] [] Required := by
  refine advance 4 6 ?_ step438870
  decide +kernel

theorem step378564 : Forces 13 101 14 [1,9,4,0,3,12,6,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step419184
  decide +kernel

theorem step305698 : Forces 13 101 13 [1,9,4,0,3,12,6,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step378564
  decide +kernel

theorem step305699 : Forces 13 101 13 [1,9,4,0,3,0,6,11,8,12,5,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212956 : Forces 13 101 12 [1,9,4,0,3,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step305696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305697⟩, True.intro⟩, step305698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212957 : Forces 13 101 12 [1,9,4,0,3,0,6,0,8,11,5,2] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906),(1,p 0x4210)] ?_
  decide +kernel

theorem step136115 : Forces 13 101 11 [1,9,4,0,3,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step212953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212954⟩, True.intro⟩, step212955⟩, True.intro⟩, step212956⟩, True.intro⟩, step212957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76054 : Forces 13 101 10 [1,9,4,0,3,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 2 ?_ step136115
  decide +kernel

theorem step76055 : Forces 13 101 10 [1,0,4,9,3,0,6,0,8,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0xc98a499250726418a1cc4162882),(417,p 0xc98a49325071e398a18c4162882)] ?_
  decide +kernel

theorem step136116 : Forces 13 101 11 [1,0,4,0,3,9,6,0,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step136117 : Forces 13 101 11 [1,10,4,0,3,9,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step136118 : Forces 13 101 11 [1,0,4,10,3,9,6,0,8,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step136119 : Forces 13 101 11 [1,0,4,0,3,9,6,10,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step136120 : Forces 13 101 11 [1,0,4,0,3,9,6,0,8,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step76056 : Forces 13 101 10 [1,0,4,0,3,9,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step136116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136117⟩, True.intro⟩, step136118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136119⟩, True.intro⟩, step136120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136121 : Forces 13 101 11 [1,0,4,0,3,0,6,9,8,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step136122 : Forces 13 101 11 [1,10,4,0,3,0,6,9,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step136123 : Forces 13 101 11 [1,0,4,10,3,0,6,9,8,0,5,2] [] Required := by
  refine collision 2 5 7 9 17 ?_
  decide +kernel

theorem step136124 : Forces 13 101 11 [1,0,4,0,3,10,6,9,8,0,5,2] [] Required := by
  refine priced 10000 [(119,p 0x326292314814a3911c831a3082),(357,p 0x326292314814a38f1c83162882),(1310,p 0xc94a48b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step136125 : Forces 13 101 11 [1,0,4,0,3,0,6,9,8,10,5,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step76057 : Forces 13 101 10 [1,0,4,0,3,0,6,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step136121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step136122⟩, True.intro⟩, step136123⟩, True.intro⟩, step136124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76058 : Forces 13 101 10 [1,0,4,0,3,0,6,0,8,9,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step35843 : Forces 13 101 9 [1,0,4,0,3,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step76053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76054⟩, True.intro⟩, step76055⟩, True.intro⟩, step76056⟩, True.intro⟩, step76057⟩, True.intro⟩, step76058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76059 : Forces 13 101 10 [1,0,4,0,3,0,6,0,0,8,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step76060 : Forces 13 101 10 [1,9,4,0,3,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step76061 : Forces 13 101 10 [1,0,4,9,3,0,6,0,0,8,5,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step76062 : Forces 13 101 10 [1,0,4,0,3,9,6,0,0,8,5,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step76063 : Forces 13 101 10 [1,0,4,0,3,0,6,9,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step76064 : Forces 13 101 10 [1,0,4,0,3,0,6,0,9,8,5,2] [] Required := by
  refine priced 4 [(1,p 0x4c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step35844 : Forces 13 101 9 [1,0,4,0,3,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step76059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step76060⟩, True.intro⟩, step76061⟩, True.intro⟩, step76062⟩, True.intro⟩, step76063⟩, step76064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16012 : Forces 13 101 8 [1,0,4,0,3,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step35838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35839⟩, True.intro⟩, step35840⟩, True.intro⟩, step35841⟩, True.intro⟩, step35842⟩, step35843⟩, step35844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7338 : Forces 13 101 7 [1,0,4,0,3,0,6,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step16012
  decide +kernel

end Pure13L101
