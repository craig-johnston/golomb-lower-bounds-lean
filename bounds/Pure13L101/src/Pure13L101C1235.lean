import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7671 : Forces 13 101 7 [1,0,5,0,0,3,0,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f1483162882),(1,p 0x1965925282641cc3cd1083122082),(1,p 0x6594c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step37141 : Forces 13 101 9 [1,6,5,0,0,3,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step37142 : Forces 13 101 9 [1,6,5,8,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step37143 : Forces 13 101 9 [1,6,5,0,8,3,0,4,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step37144 : Forces 13 101 9 [1,6,5,0,0,3,8,4,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step37145 : Forces 13 101 9 [1,6,5,0,0,3,0,4,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step78366 : Forces 13 101 10 [1,6,5,0,0,3,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78367 : Forces 13 101 10 [1,6,5,9,0,3,0,4,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78368 : Forces 13 101 10 [1,6,5,0,9,3,0,4,0,8,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step78369 : Forces 13 101 10 [1,6,5,0,0,3,9,4,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step78370 : Forces 13 101 10 [1,6,5,0,0,3,0,4,9,8,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step78371 : Forces 13 101 10 [1,6,5,0,0,3,0,4,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step37146 : Forces 13 101 9 [1,6,5,0,0,3,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step78366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78367⟩, step78368⟩, True.intro⟩, step78369⟩, True.intro⟩, step78370⟩, True.intro⟩, step78371⟩, True.intro⟩
  decide +kernel

theorem step78372 : Forces 13 101 10 [1,6,5,0,0,3,0,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step78373 : Forces 13 101 10 [1,6,5,9,0,3,0,4,0,0,8,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0a9273111ca40c51862883142),(1072,p 0x32a94941120e61a3148),(535,p 0xba64a50448398314a),(715,p 0x4a52)] ?_
  decide +kernel

theorem step78374 : Forces 13 101 10 [1,6,5,0,9,3,0,4,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step78375 : Forces 13 101 10 [1,6,5,0,0,3,9,4,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step420282 : Forces 13 101 15 [1,6,5,0,0,3,0,4,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step439378 : Forces 13 101 16 [1,6,5,14,0,3,0,4,9,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step447156 : Forces 13 101 17 [1,6,5,14,15,3,0,4,9,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447157 : Forces 13 101 17 [1,6,5,14,15,3,16,4,9,0,8,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step447158 : Forces 13 101 17 [1,6,5,14,15,3,0,4,9,16,8,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step439379 : Forces 13 101 16 [1,6,5,14,15,3,0,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step447156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447157⟩, True.intro⟩, True.intro⟩, step447158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439380 : Forces 13 101 16 [1,6,5,14,0,3,15,4,9,0,8,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step439381 : Forces 13 101 16 [1,6,5,14,0,3,0,4,9,15,8,2] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step420283 : Forces 13 101 15 [1,6,5,14,0,3,0,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step439378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439379⟩, True.intro⟩, step439380⟩, True.intro⟩, True.intro⟩, step439381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420284 : Forces 13 101 15 [1,6,5,0,14,3,0,4,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step420285 : Forces 13 101 15 [1,6,5,0,0,3,14,4,9,0,8,2] [] Required := by
  refine priced 2 [(1,p 0xa5286922106)] ?_
  decide +kernel

theorem step439382 : Forces 13 101 16 [1,6,5,0,0,3,0,4,9,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step439383 : Forces 13 101 16 [1,6,5,15,0,3,0,4,9,14,8,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step447159 : Forces 13 101 17 [1,6,5,0,15,3,0,4,9,14,8,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447160 : Forces 13 101 17 [1,6,5,16,15,3,0,4,9,14,8,2] [] Required := by
  refine collision 3 5 8 11 31 ?_
  decide +kernel

theorem step447161 : Forces 13 101 17 [1,6,5,0,15,3,16,4,9,14,8,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step439384 : Forces 13 101 16 [1,6,5,0,15,3,0,4,9,14,8,2] [] Required := by
  refine splitGap ?_ step447159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447160⟩, True.intro⟩, True.intro⟩, step447161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439385 : Forces 13 101 16 [1,6,5,0,0,3,15,4,9,14,8,2] [] Required := by
  refine collision 5 8 9 11 22 ?_
  decide +kernel

theorem step420286 : Forces 13 101 15 [1,6,5,0,0,3,0,4,9,14,8,2] [] Required := by
  refine splitGap ?_ step439382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439383⟩, step439384⟩, True.intro⟩, step439385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380774 : Forces 13 101 14 [1,6,5,0,0,3,0,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step420282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420283⟩, step420284⟩, True.intro⟩, step420285⟩, True.intro⟩, True.intro⟩, step420286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308682 : Forces 13 101 13 [1,6,5,0,0,3,0,4,9,0,8,2] [] Required := by
  refine advance 7 9 ?_ step380774
  decide +kernel

theorem step215838 : Forces 13 101 12 [1,6,5,0,0,3,0,4,9,0,8,2] [] Required := by
  refine advance 0 3 ?_ step308682
  decide +kernel

theorem step138707 : Forces 13 101 11 [1,6,5,0,0,3,0,4,9,0,8,2] [] Required := by
  refine advance 1 3 ?_ step215838
  decide +kernel

theorem step78376 : Forces 13 101 10 [1,6,5,0,0,3,0,4,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138707
  decide +kernel

theorem step380775 : Forces 13 101 14 [1,6,5,0,0,3,0,4,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step380776 : Forces 13 101 14 [1,6,5,13,0,3,0,4,0,9,8,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step420287 : Forces 13 101 15 [1,6,5,0,13,3,0,4,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step420288 : Forces 13 101 15 [1,6,5,14,13,3,0,4,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step420289 : Forces 13 101 15 [1,6,5,0,13,3,14,4,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step420290 : Forces 13 101 15 [1,6,5,0,13,3,0,4,14,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x111ce6122106),(1,p 0x1ce7122106)] ?_
  decide +kernel

theorem step380777 : Forces 13 101 14 [1,6,5,0,13,3,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step420287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420288⟩, True.intro⟩, True.intro⟩, step420289⟩, True.intro⟩, step420290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380778 : Forces 13 101 14 [1,6,5,0,0,3,13,4,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step380779 : Forces 13 101 14 [1,6,5,0,0,3,0,4,13,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step308683 : Forces 13 101 13 [1,6,5,0,0,3,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step380775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380776⟩, step380777⟩, True.intro⟩, step380778⟩, True.intro⟩, step380779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215839 : Forces 13 101 12 [1,6,5,0,0,3,0,4,0,9,8,2] [] Required := by
  refine advance 0 3 ?_ step308683
  decide +kernel

theorem step138708 : Forces 13 101 11 [1,6,5,0,0,3,0,4,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step215839
  decide +kernel

theorem step78377 : Forces 13 101 10 [1,6,5,0,0,3,0,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138708
  decide +kernel

theorem step37147 : Forces 13 101 9 [1,6,5,0,0,3,0,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step78372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78373⟩, step78374⟩, True.intro⟩, step78375⟩, True.intro⟩, step78376⟩, step78377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16638 : Forces 13 101 8 [1,6,5,0,0,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step37141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37142⟩, step37143⟩, True.intro⟩, step37144⟩, True.intro⟩, step37145⟩, step37146⟩, step37147⟩, True.intro⟩
  decide +kernel

theorem step7672 : Forces 13 101 7 [1,6,5,0,0,3,0,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16638
  decide +kernel

theorem step7673 : Forces 13 101 7 [1,0,5,6,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step16639 : Forces 13 101 8 [1,0,5,0,6,3,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step16640 : Forces 13 101 8 [1,7,5,0,6,3,0,4,0,0,0,2] [] Required := by
  refine priced 40 [(2,p 0x65964c4a0a92730939488e41862083102),(1,p 0x65964c4a0a92730939468c41852082902),(2,p 0x6554c94a041ce),(6,p 0x325294)] ?_
  decide +kernel

theorem step16641 : Forces 13 101 8 [1,0,5,7,6,3,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step16642 : Forces 13 101 8 [1,0,5,0,6,3,7,4,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step16643 : Forces 13 101 8 [1,0,5,0,6,3,0,4,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step37148 : Forces 13 101 9 [1,0,5,0,6,3,0,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step37149 : Forces 13 101 9 [1,8,5,0,6,3,0,4,0,7,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step37150 : Forces 13 101 9 [1,0,5,8,6,3,0,4,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step37151 : Forces 13 101 9 [1,0,5,0,6,3,8,4,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37152 : Forces 13 101 9 [1,0,5,0,6,3,0,4,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step215840 : Forces 13 101 12 [1,0,5,0,6,3,0,4,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step215841 : Forces 13 101 12 [1,11,5,0,6,3,0,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step215842 : Forces 13 101 12 [1,0,5,11,6,3,0,4,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step215843 : Forces 13 101 12 [1,0,5,0,6,3,11,4,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215844 : Forces 13 101 12 [1,0,5,0,6,3,0,4,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138709 : Forces 13 101 11 [1,0,5,0,6,3,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step215840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215841⟩, True.intro⟩, step215842⟩, True.intro⟩, True.intro⟩, step215843⟩, True.intro⟩, step215844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78378 : Forces 13 101 10 [1,0,5,0,6,3,0,4,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step138709
  decide +kernel

theorem step37153 : Forces 13 101 9 [1,0,5,0,6,3,0,4,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step78378
  decide +kernel

theorem step16644 : Forces 13 101 8 [1,0,5,0,6,3,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step37148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37149⟩, True.intro⟩, step37150⟩, True.intro⟩, True.intro⟩, step37151⟩, True.intro⟩, step37152⟩, True.intro⟩, step37153⟩, True.intro⟩
  decide +kernel

theorem step16645 : Forces 13 101 8 [1,0,5,0,6,3,0,4,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7674 : Forces 13 101 7 [1,0,5,0,6,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step16639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16640⟩, True.intro⟩, step16641⟩, True.intro⟩, True.intro⟩, step16642⟩, True.intro⟩, step16643⟩, step16644⟩, step16645⟩, True.intro⟩
  decide +kernel

theorem step7675 : Forces 13 101 7 [1,0,5,0,0,3,6,4,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step7676 : Forces 13 101 7 [1,0,5,0,0,3,0,4,6,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0xcb2629231482a49cc4cd18831a3082),(909,p 0xcb2629231482649cc44d1883122082),(364,p 0xc5ac78e730b10840e1882),(181,p 0xc5ac39ce10840e1882)] ?_
  decide +kernel

theorem step16646 : Forces 13 101 8 [1,0,5,0,0,3,0,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78379 : Forces 13 101 10 [1,7,5,0,0,3,0,4,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step78380 : Forces 13 101 10 [1,7,5,9,0,3,0,4,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a94731120a40c51862883142),(2,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step78381 : Forces 13 101 10 [1,7,5,0,9,3,0,4,0,6,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step78382 : Forces 13 101 10 [1,7,5,0,0,3,9,4,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step78383 : Forces 13 101 10 [1,7,5,0,0,3,0,4,9,6,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step138710 : Forces 13 101 11 [1,7,5,0,0,3,0,4,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step138711 : Forces 13 101 11 [1,7,5,10,0,3,0,4,0,6,9,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step138712 : Forces 13 101 11 [1,7,5,0,10,3,0,4,0,6,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step138713 : Forces 13 101 11 [1,7,5,0,0,3,10,4,0,6,9,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step138714 : Forces 13 101 11 [1,7,5,0,0,3,0,4,10,6,9,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step78384 : Forces 13 101 10 [1,7,5,0,0,3,0,4,0,6,9,2] [] Required := by
  refine splitGap ?_ step138710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138711⟩, step138712⟩, True.intro⟩, step138713⟩, True.intro⟩, step138714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37154 : Forces 13 101 9 [1,7,5,0,0,3,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step78379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78380⟩, step78381⟩, True.intro⟩, step78382⟩, True.intro⟩, step78383⟩, True.intro⟩, step78384⟩, True.intro⟩
  decide +kernel

theorem step16647 : Forces 13 101 8 [1,7,5,0,0,3,0,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step37154
  decide +kernel

theorem step16648 : Forces 13 101 8 [1,0,5,7,0,3,0,4,0,6,0,2] [] Required := by
  refine priced 10002 [(476,p 0x64c5a8c98941528e622394818a3122082),(147,p 0x64c5a8c96941120e61a314818a3122082),(128,p 0x64c5a8a94941120e61a314814a3122082),(787,p 0x64c5a8a92941120e61a314814a3122082),(129,p 0xc98b51525282241cc18a5122082)] ?_
  decide +kernel

theorem step37155 : Forces 13 101 9 [1,0,5,0,7,3,0,4,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step37156 : Forces 13 101 9 [1,8,5,0,7,3,0,4,0,6,0,2] [] Required := by
  refine priced 10004 [(167,p 0x3262d464c4a0a94730939488e41862083102),(500,p 0x3262d464c4a0a94730939478c41862083102),(333,p 0xc98b51529282241cc1ce5162106),(3333,p 0x5ad6)] ?_
  decide +kernel

theorem step37157 : Forces 13 101 9 [1,0,5,8,7,3,0,4,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step37158 : Forces 13 101 9 [1,0,5,0,7,3,8,4,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step37159 : Forces 13 101 9 [1,0,5,0,7,3,0,4,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step37160 : Forces 13 101 9 [1,0,5,0,7,3,0,4,0,6,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16649 : Forces 13 101 8 [1,0,5,0,7,3,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step37155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37156⟩, True.intro⟩, step37157⟩, True.intro⟩, True.intro⟩, step37158⟩, True.intro⟩, step37159⟩, True.intro⟩, step37160⟩, True.intro⟩
  decide +kernel

theorem step16650 : Forces 13 101 8 [1,0,5,0,0,3,7,4,0,6,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step16651 : Forces 13 101 8 [1,0,5,0,0,3,0,4,7,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step37161 : Forces 13 101 9 [1,0,5,0,0,3,0,4,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step37162 : Forces 13 101 9 [1,8,5,0,0,3,0,4,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37163 : Forces 13 101 9 [1,0,5,8,0,3,0,4,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step138715 : Forces 13 101 11 [1,0,5,0,8,3,0,4,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138716 : Forces 13 101 11 [1,10,5,0,8,3,0,4,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step138717 : Forces 13 101 11 [1,0,5,10,8,3,0,4,0,6,7,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step138718 : Forces 13 101 11 [1,0,5,0,8,3,10,4,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138719 : Forces 13 101 11 [1,0,5,0,8,3,0,4,10,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step78385 : Forces 13 101 10 [1,0,5,0,8,3,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step138715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138716⟩, True.intro⟩, step138717⟩, True.intro⟩, True.intro⟩, step138718⟩, True.intro⟩, step138719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37164 : Forces 13 101 9 [1,0,5,0,8,3,0,4,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step78385
  decide +kernel

theorem step37165 : Forces 13 101 9 [1,0,5,0,0,3,8,4,0,6,7,2] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step37166 : Forces 13 101 9 [1,0,5,0,0,3,0,4,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step16652 : Forces 13 101 8 [1,0,5,0,0,3,0,4,0,6,7,2] [] Required := by
  refine splitGap ?_ step37161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37162⟩, True.intro⟩, step37163⟩, step37164⟩, True.intro⟩, step37165⟩, True.intro⟩, step37166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7677 : Forces 13 101 7 [1,0,5,0,0,3,0,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step16646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16647⟩, True.intro⟩, step16648⟩, step16649⟩, True.intro⟩, step16650⟩, True.intro⟩, step16651⟩, True.intro⟩, step16652⟩, True.intro⟩
  decide +kernel

theorem step16653 : Forces 13 101 8 [1,0,5,0,0,3,0,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step16654 : Forces 13 101 8 [1,7,5,0,0,3,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16655 : Forces 13 101 8 [1,0,5,7,0,3,0,4,0,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x32c96941324e622314818a3122082),(834,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step78386 : Forces 13 101 10 [1,0,5,0,7,3,0,4,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step78387 : Forces 13 101 10 [1,9,5,0,7,3,0,4,0,0,6,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step78388 : Forces 13 101 10 [1,0,5,9,7,3,0,4,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step78389 : Forces 13 101 10 [1,0,5,0,7,3,9,4,0,0,6,2] [] Required := by
  refine priced 10009 [(48,p 0x1964c4a0624e31261892952483224082),(240,p 0x1964c4a0624e31261892932483224082),(49,p 0x1964c4a0624e31261892931c831a3082),(1298,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step78390 : Forces 13 101 10 [1,0,5,0,7,3,0,4,9,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e612728d1883162882),(555,p 0x19314918a41324e612728d1883122082),(1111,p 0xa1082)] ?_
  decide +kernel

theorem step215845 : Forces 13 101 12 [1,0,5,0,7,3,0,4,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step215846 : Forces 13 101 12 [1,11,5,0,7,3,0,4,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step215847 : Forces 13 101 12 [1,0,5,11,7,3,0,4,0,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step215848 : Forces 13 101 12 [1,0,5,0,7,3,11,4,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step215849 : Forces 13 101 12 [1,0,5,0,7,3,0,4,11,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step138720 : Forces 13 101 11 [1,0,5,0,7,3,0,4,0,9,6,2] [] Required := by
  refine splitGap ?_ step215845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215846⟩, True.intro⟩, step215847⟩, True.intro⟩, True.intro⟩, step215848⟩, True.intro⟩, step215849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78391 : Forces 13 101 10 [1,0,5,0,7,3,0,4,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step138720
  decide +kernel

theorem step37167 : Forces 13 101 9 [1,0,5,0,7,3,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step78386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78387⟩, True.intro⟩, step78388⟩, True.intro⟩, True.intro⟩, step78389⟩, True.intro⟩, step78390⟩, step78391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16656 : Forces 13 101 8 [1,0,5,0,7,3,0,4,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step37167
  decide +kernel

theorem step16657 : Forces 13 101 8 [1,0,5,0,0,3,7,4,0,0,6,2] [] Required := by
  refine priced 10003 [(92,p 0x32c98940c49c624c4d120831e3882),(917,p 0x32c94940949c4a4c44d1483122082),(230,p 0xca64a503c91083122082),(206,p 0xca64a503c910830e1882),(229,p 0x324a5234910830e1882),(69,p 0x62942c910830e1882)] ?_
  decide +kernel

theorem step16658 : Forces 13 101 8 [1,0,5,0,0,3,0,4,7,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x32629231482649cc44d1883162882),(790,p 0x32629231482649cc44d1883122082),(526,p 0x294a2239cc34910830e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step78392 : Forces 13 101 10 [1,0,5,0,0,3,0,4,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78393 : Forces 13 101 10 [1,9,5,0,0,3,0,4,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step138721 : Forces 13 101 11 [1,0,5,9,0,3,0,4,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step138722 : Forces 13 101 11 [1,10,5,9,0,3,0,4,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step138723 : Forces 13 101 11 [1,0,5,9,10,3,0,4,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step138724 : Forces 13 101 11 [1,0,5,9,0,3,10,4,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138725 : Forces 13 101 11 [1,0,5,9,0,3,0,4,10,7,6,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step78394 : Forces 13 101 10 [1,0,5,9,0,3,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step138721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138722⟩, True.intro⟩, True.intro⟩, step138723⟩, True.intro⟩, step138724⟩, True.intro⟩, step138725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138726 : Forces 13 101 11 [1,0,5,0,9,3,0,4,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138727 : Forces 13 101 11 [1,10,5,0,9,3,0,4,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step138728 : Forces 13 101 11 [1,0,5,10,9,3,0,4,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step138729 : Forces 13 101 11 [1,0,5,0,9,3,10,4,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step138730 : Forces 13 101 11 [1,0,5,0,9,3,0,4,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step78395 : Forces 13 101 10 [1,0,5,0,9,3,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step138726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138727⟩, True.intro⟩, step138728⟩, True.intro⟩, True.intro⟩, step138729⟩, True.intro⟩, step138730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78396 : Forces 13 101 10 [1,0,5,0,0,3,9,4,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step78397 : Forces 13 101 10 [1,0,5,0,0,3,0,4,9,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step37168 : Forces 13 101 9 [1,0,5,0,0,3,0,4,0,7,6,2] [] Required := by
  refine splitGap ?_ step78392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78393⟩, True.intro⟩, step78394⟩, step78395⟩, True.intro⟩, step78396⟩, True.intro⟩, step78397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16659 : Forces 13 101 8 [1,0,5,0,0,3,0,4,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step37168
  decide +kernel

theorem step7678 : Forces 13 101 7 [1,0,5,0,0,3,0,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step16653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16654⟩, True.intro⟩, step16655⟩, step16656⟩, True.intro⟩, step16657⟩, True.intro⟩, step16658⟩, step16659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3018 : Forces 13 101 6 [1,0,5,0,0,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7672⟩, True.intro⟩, step7673⟩, step7674⟩, True.intro⟩, step7675⟩, True.intro⟩, step7676⟩, step7677⟩, step7678⟩, True.intro⟩
  decide +kernel

end Pure13L101
