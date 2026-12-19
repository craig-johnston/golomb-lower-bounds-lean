import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5992 : Forces 13 101 7 [1,0,0,0,5,0,0,2,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step5993 : Forces 13 101 7 [1,6,0,0,5,0,0,2,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step28373 : Forces 13 101 9 [1,0,6,0,5,0,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step113425 : Forces 13 101 11 [1,8,6,0,5,0,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step113426 : Forces 13 101 11 [1,8,6,10,5,0,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step113427 : Forces 13 101 11 [1,8,6,0,5,10,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step181173 : Forces 13 101 12 [1,8,6,0,5,0,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step181174 : Forces 13 101 12 [1,8,6,11,5,0,10,2,0,0,4,3] [] Required := by
  refine priced 10002 [(345,p 0x1964c4a05a4e4c83143188),(1724,p 0xca64a50252722318a),(345,p 0x194c94a0318c)] ?_
  decide +kernel

theorem step358472 : Forces 13 101 14 [1,8,6,0,5,11,10,2,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step358473 : Forces 13 101 14 [1,8,6,13,5,11,10,2,0,0,4,3] [] Required := by
  refine collision 0 4 4 8 28 ?_
  decide +kernel

theorem step358474 : Forces 13 101 14 [1,8,6,0,5,11,10,2,13,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358475 : Forces 13 101 14 [1,8,6,0,5,11,10,2,0,13,4,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step269025 : Forces 13 101 13 [1,8,6,0,5,11,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step358472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358474⟩, step358475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181175 : Forces 13 101 12 [1,8,6,0,5,11,10,2,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step269025
  decide +kernel

theorem step181176 : Forces 13 101 12 [1,8,6,0,5,0,10,2,11,0,4,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step181177 : Forces 13 101 12 [1,8,6,0,5,0,10,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step113428 : Forces 13 101 11 [1,8,6,0,5,0,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181174⟩, True.intro⟩, step181175⟩, True.intro⟩, True.intro⟩, step181176⟩, step181177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113429 : Forces 13 101 11 [1,8,6,0,5,0,0,2,10,0,4,3] [] Required := by
  refine priced 9996 [(345,p 0x19314918a4174c931468c41852082902),(345,p 0x19314918a4134c931468c41852082902),(344,p 0x19314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step113430 : Forces 13 101 11 [1,8,6,0,5,0,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step60802 : Forces 13 101 10 [1,8,6,0,5,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113426⟩, True.intro⟩, step113427⟩, step113428⟩, True.intro⟩, step113429⟩, step113430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28374 : Forces 13 101 9 [1,8,6,0,5,0,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step60802
  decide +kernel

theorem step28375 : Forces 13 101 9 [1,0,6,8,5,0,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(411,p 0x32c9894154c8314318818c3162882),(222,p 0x32c9894134c8314318818c3162882),(126,p 0x1964b4a09a2418a18c4162882),(159,p 0xcae52504d120c5162882),(601,p 0xca64a5045118c50e1882),(32,p 0x32992941118c60e1882),(31,p 0xa92949118c60e1882)] ?_
  decide +kernel

theorem step60803 : Forces 13 101 10 [1,0,6,0,5,8,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step181178 : Forces 13 101 12 [1,9,6,0,5,8,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step181179 : Forces 13 101 12 [1,9,6,11,5,8,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step181180 : Forces 13 101 12 [1,9,6,0,5,8,11,2,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step181181 : Forces 13 101 12 [1,9,6,0,5,8,0,2,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step181182 : Forces 13 101 12 [1,9,6,0,5,8,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113431 : Forces 13 101 11 [1,9,6,0,5,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181179⟩, True.intro⟩, True.intro⟩, step181180⟩, True.intro⟩, step181181⟩, step181182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60804 : Forces 13 101 10 [1,9,6,0,5,8,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step113431
  decide +kernel

theorem step60805 : Forces 13 101 10 [1,0,6,9,5,8,0,2,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step60806 : Forces 13 101 10 [1,0,6,0,5,8,9,2,0,0,4,3] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a0624e312612929120831a3082),(652,p 0x32992940b10830e1882),(217,p 0x32992940910830e1882),(218,p 0x2e992940910830e1882),(217,p 0xba64a5010840e1882)] ?_
  decide +kernel

theorem step60807 : Forces 13 101 10 [1,0,6,0,5,8,0,2,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step60808 : Forces 13 101 10 [1,0,6,0,5,8,0,2,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step28376 : Forces 13 101 9 [1,0,6,0,5,8,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60804⟩, True.intro⟩, step60805⟩, True.intro⟩, True.intro⟩, step60806⟩, True.intro⟩, step60807⟩, step60808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60809 : Forces 13 101 10 [1,0,6,0,5,0,8,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step60810 : Forces 13 101 10 [1,9,6,0,5,0,8,2,0,0,4,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step60811 : Forces 13 101 10 [1,0,6,9,5,0,8,2,0,0,4,3] [] Required := by
  refine priced 10000 [(411,p 0x1964c4a0524e4c8314318818c3162882),(222,p 0x1964c4a04a4e4c8314318818c3162882),(126,p 0xcb25a50252722418a18c4162882),(159,p 0x657292812939120c5162882),(601,p 0x32992941118c50e1882),(32,p 0xca64a5018c60e1882),(31,p 0x2a4a5218c60e1882)] ?_
  decide +kernel

theorem step60812 : Forces 13 101 10 [1,0,6,0,5,9,8,2,0,0,4,3] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a0624e312612929120831a3082),(652,p 0x32992940b10830e1882),(217,p 0x32992940910830e1882),(218,p 0x2e992940910830e1882),(217,p 0xba64a5010840e1882)] ?_
  decide +kernel

theorem step60813 : Forces 13 101 10 [1,0,6,0,5,0,8,2,9,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step181183 : Forces 13 101 12 [1,0,6,0,5,0,8,2,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step408654 : Forces 13 101 15 [1,11,6,0,5,0,8,2,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408655 : Forces 13 101 15 [1,11,6,14,5,0,8,2,0,9,4,3] [] Required := by
  refine priced 9999 [(833,p 0xc98940a49c89062873103186),(834,p 0x1325281e318a)] ?_
  decide +kernel

theorem step434097 : Forces 13 101 16 [1,11,6,0,5,14,8,2,0,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step434098 : Forces 13 101 16 [1,11,6,15,5,14,8,2,0,9,4,3] [] Required := by
  refine priced 2 [(1,p 0x264a50)] ?_
  decide +kernel

theorem step434099 : Forces 13 101 16 [1,11,6,0,5,14,8,2,15,9,4,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step408656 : Forces 13 101 15 [1,11,6,0,5,14,8,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step434097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408657 : Forces 13 101 15 [1,11,6,0,5,0,8,2,14,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step358476 : Forces 13 101 14 [1,11,6,0,5,0,8,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step408654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408655⟩, True.intro⟩, step408656⟩, True.intro⟩, True.intro⟩, step408657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269026 : Forces 13 101 13 [1,11,6,0,5,0,8,2,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step358476
  decide +kernel

theorem step181184 : Forces 13 101 12 [1,11,6,0,5,0,8,2,0,9,4,3] [] Required := by
  refine advance 0 2 ?_ step269026
  decide +kernel

theorem step181185 : Forces 13 101 12 [1,0,6,11,5,0,8,2,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step181186 : Forces 13 101 12 [1,0,6,0,5,11,8,2,0,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step181187 : Forces 13 101 12 [1,0,6,0,5,0,8,2,11,9,4,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step113432 : Forces 13 101 11 [1,0,6,0,5,0,8,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step181183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step181184⟩, True.intro⟩, step181185⟩, True.intro⟩, step181186⟩, True.intro⟩, True.intro⟩, step181187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60814 : Forces 13 101 10 [1,0,6,0,5,0,8,2,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step113432
  decide +kernel

theorem step28377 : Forces 13 101 9 [1,0,6,0,5,0,8,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60810⟩, True.intro⟩, step60811⟩, True.intro⟩, step60812⟩, True.intro⟩, True.intro⟩, step60813⟩, step60814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28378 : Forces 13 101 9 [1,0,6,0,5,0,0,2,8,0,4,3] [] Required := by
  refine priced 164 [(2,p 0x326292314832a9262911883162882),(2,p 0x326292314832a92628d1883162882),(2,p 0x32629231482e992628d1883162882),(10,p 0x326292314826990628d1883162882),(3,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step60815 : Forces 13 101 10 [1,0,6,0,5,0,0,2,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step60816 : Forces 13 101 10 [1,9,6,0,5,0,0,2,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step60817 : Forces 13 101 10 [1,0,6,9,5,0,0,2,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step113433 : Forces 13 101 11 [1,0,6,0,5,9,0,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step113434 : Forces 13 101 11 [1,10,6,0,5,9,0,2,0,8,4,3] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0a90730839468c41852082902),(1667,p 0x12948839c2108)] ?_
  decide +kernel

theorem step113435 : Forces 13 101 11 [1,0,6,10,5,9,0,2,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step113436 : Forces 13 101 11 [1,0,6,0,5,9,10,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113437 : Forces 13 101 11 [1,0,6,0,5,9,0,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60818 : Forces 13 101 10 [1,0,6,0,5,9,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113434⟩, True.intro⟩, step113435⟩, True.intro⟩, True.intro⟩, step113436⟩, True.intro⟩, step113437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113438 : Forces 13 101 11 [1,0,6,0,5,0,9,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step113439 : Forces 13 101 11 [1,10,6,0,5,0,9,2,0,8,4,3] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step113440 : Forces 13 101 11 [1,0,6,10,5,0,9,2,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step113441 : Forces 13 101 11 [1,0,6,0,5,10,9,2,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step113442 : Forces 13 101 11 [1,0,6,0,5,0,9,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60819 : Forces 13 101 10 [1,0,6,0,5,0,9,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113439⟩, True.intro⟩, step113440⟩, True.intro⟩, step113441⟩, True.intro⟩, True.intro⟩, step113442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60820 : Forces 13 101 10 [1,0,6,0,5,0,0,2,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step28379 : Forces 13 101 9 [1,0,6,0,5,0,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step60815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60816⟩, True.intro⟩, step60817⟩, True.intro⟩, step60818⟩, step60819⟩, True.intro⟩, step60820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13000 : Forces 13 101 8 [1,0,6,0,5,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step28373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28374⟩, True.intro⟩, step28375⟩, True.intro⟩, step28376⟩, step28377⟩, True.intro⟩, step28378⟩, step28379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5994 : Forces 13 101 7 [1,0,6,0,5,0,0,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13000
  decide +kernel

theorem step5995 : Forces 13 101 7 [1,0,0,6,5,0,0,2,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step28380 : Forces 13 101 9 [1,0,0,0,5,6,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step113443 : Forces 13 101 11 [1,8,0,0,5,6,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step269027 : Forces 13 101 13 [1,8,10,0,5,6,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step269028 : Forces 13 101 13 [1,8,10,12,5,6,0,2,0,0,4,3] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step269029 : Forces 13 101 13 [1,8,10,0,5,6,12,2,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step269030 : Forces 13 101 13 [1,8,10,0,5,6,0,2,12,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step269031 : Forces 13 101 13 [1,8,10,0,5,6,0,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step181188 : Forces 13 101 12 [1,8,10,0,5,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step269027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269028⟩, True.intro⟩, True.intro⟩, step269029⟩, True.intro⟩, step269030⟩, step269031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113444 : Forces 13 101 11 [1,8,10,0,5,6,0,2,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step181188
  decide +kernel

theorem step113445 : Forces 13 101 11 [1,8,0,10,5,6,0,2,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step113446 : Forces 13 101 11 [1,8,0,0,5,6,10,2,0,0,4,3] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step113447 : Forces 13 101 11 [1,8,0,0,5,6,0,2,10,0,4,3] [] Required := by
  refine priced 9997 [(357,p 0x19314918a41524e612729134618830c2),(714,p 0x19314918a41324e610728d2c418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step269032 : Forces 13 101 13 [1,8,0,0,5,6,0,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step358477 : Forces 13 101 14 [1,8,12,0,5,6,0,2,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step358478 : Forces 13 101 14 [1,8,12,13,5,6,0,2,0,10,4,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c8)] ?_
  decide +kernel

theorem step358479 : Forces 13 101 14 [1,8,12,0,5,6,13,2,0,10,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step358480 : Forces 13 101 14 [1,8,12,0,5,6,0,2,13,10,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step269033 : Forces 13 101 13 [1,8,12,0,5,6,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step358477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358478⟩, True.intro⟩, True.intro⟩, step358479⟩, True.intro⟩, step358480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269034 : Forces 13 101 13 [1,8,0,12,5,6,0,2,0,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step269035 : Forces 13 101 13 [1,8,0,0,5,6,12,2,0,10,4,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step269036 : Forces 13 101 13 [1,8,0,0,5,6,0,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step181189 : Forces 13 101 12 [1,8,0,0,5,6,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step269032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269033⟩, step269034⟩, True.intro⟩, True.intro⟩, step269035⟩, True.intro⟩, step269036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113448 : Forces 13 101 11 [1,8,0,0,5,6,0,2,0,10,4,3] [] Required := by
  refine advance 4 6 ?_ step181189
  decide +kernel

theorem step60821 : Forces 13 101 10 [1,8,0,0,5,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113444⟩, step113445⟩, True.intro⟩, True.intro⟩, step113446⟩, True.intro⟩, step113447⟩, step113448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28381 : Forces 13 101 9 [1,8,0,0,5,6,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step60821
  decide +kernel

theorem step60822 : Forces 13 101 10 [1,0,8,0,5,6,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step269037 : Forces 13 101 13 [1,9,8,0,5,6,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step269038 : Forces 13 101 13 [1,9,8,12,5,6,0,2,0,0,4,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step269039 : Forces 13 101 13 [1,9,8,0,5,6,12,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step269040 : Forces 13 101 13 [1,9,8,0,5,6,0,2,12,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step358481 : Forces 13 101 14 [1,9,8,0,5,6,0,2,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step358482 : Forces 13 101 14 [1,9,8,13,5,6,0,2,0,12,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step358483 : Forces 13 101 14 [1,9,8,0,5,6,13,2,0,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step358484 : Forces 13 101 14 [1,9,8,0,5,6,0,2,13,12,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step269041 : Forces 13 101 13 [1,9,8,0,5,6,0,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step358481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358482⟩, True.intro⟩, True.intro⟩, step358483⟩, True.intro⟩, step358484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181190 : Forces 13 101 12 [1,9,8,0,5,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step269037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269038⟩, True.intro⟩, True.intro⟩, step269039⟩, True.intro⟩, step269040⟩, step269041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113449 : Forces 13 101 11 [1,9,8,0,5,6,0,2,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step181190
  decide +kernel

theorem step60823 : Forces 13 101 10 [1,9,8,0,5,6,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step113449
  decide +kernel

theorem step60824 : Forces 13 101 10 [1,0,8,9,5,6,0,2,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step60825 : Forces 13 101 10 [1,0,8,0,5,6,9,2,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60826 : Forces 13 101 10 [1,0,8,0,5,6,0,2,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step113450 : Forces 13 101 11 [1,0,8,0,5,6,0,2,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step113451 : Forces 13 101 11 [1,10,8,0,5,6,0,2,0,9,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step113452 : Forces 13 101 11 [1,0,8,10,5,6,0,2,0,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step113453 : Forces 13 101 11 [1,0,8,0,5,6,10,2,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step113454 : Forces 13 101 11 [1,0,8,0,5,6,0,2,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step60827 : Forces 13 101 10 [1,0,8,0,5,6,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step113450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113451⟩, True.intro⟩, step113452⟩, True.intro⟩, True.intro⟩, step113453⟩, True.intro⟩, step113454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28382 : Forces 13 101 9 [1,0,8,0,5,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60823⟩, True.intro⟩, step60824⟩, True.intro⟩, True.intro⟩, step60825⟩, True.intro⟩, step60826⟩, step60827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28383 : Forces 13 101 9 [1,0,0,8,5,6,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(118,p 0x32c98941524e610728839069a3082),(706,p 0x32c98941524e61072883906962882),(117,p 0x32c98941120e61072883906962882),(353,p 0xb52838a1082)] ?_
  decide +kernel

theorem step28384 : Forces 13 101 9 [1,0,0,0,5,6,8,2,0,0,4,3] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a04a4e25261e5962882),(834,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step28385 : Forces 13 101 9 [1,0,0,0,5,6,0,2,8,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a49cc24e51a6962882)] ?_
  decide +kernel

theorem step60828 : Forces 13 101 10 [1,0,0,0,5,6,0,2,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step358485 : Forces 13 101 14 [1,9,0,0,5,6,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408658 : Forces 13 101 15 [1,9,13,0,5,6,0,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445158 : Forces 13 101 17 [1,9,13,14,5,6,0,2,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445159 : Forces 13 101 17 [1,9,13,14,5,6,16,2,0,8,4,3] [] Required := by
  refine collision 1 3 5 7 22 ?_
  decide +kernel

theorem step445160 : Forces 13 101 17 [1,9,13,14,5,6,0,2,16,8,4,3] [] Required := by
  refine priced 7 [(1,p 0x4c839841ca)] ?_
  decide +kernel

theorem step434100 : Forces 13 101 16 [1,9,13,14,5,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step445158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445159⟩, True.intro⟩, step445160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408659 : Forces 13 101 15 [1,9,13,14,5,6,0,2,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step434100
  decide +kernel

theorem step408660 : Forces 13 101 15 [1,9,13,0,5,6,14,2,0,8,4,3] [] Required := by
  refine collision 1 3 5 8 22 ?_
  decide +kernel

theorem step408661 : Forces 13 101 15 [1,9,13,0,5,6,0,2,14,8,4,3] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step358486 : Forces 13 101 14 [1,9,13,0,5,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408659⟩, True.intro⟩, True.intro⟩, step408660⟩, True.intro⟩, step408661⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408662 : Forces 13 101 15 [1,9,0,13,5,6,0,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408663 : Forces 13 101 15 [1,9,14,13,5,6,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step408664 : Forces 13 101 15 [1,9,0,13,5,6,14,2,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x2a52501c318818c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step408665 : Forces 13 101 15 [1,9,0,13,5,6,0,2,14,8,4,3] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step358487 : Forces 13 101 14 [1,9,0,13,5,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408664⟩, True.intro⟩, step408665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358488 : Forces 13 101 14 [1,9,0,0,5,6,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358489 : Forces 13 101 14 [1,9,0,0,5,6,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269042 : Forces 13 101 13 [1,9,0,0,5,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358486⟩, step358487⟩, True.intro⟩, True.intro⟩, step358488⟩, True.intro⟩, step358489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181191 : Forces 13 101 12 [1,9,0,0,5,6,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269042
  decide +kernel

theorem step113455 : Forces 13 101 11 [1,9,0,0,5,6,0,2,0,8,4,3] [] Required := by
  refine advance 4 6 ?_ step181191
  decide +kernel

theorem step60829 : Forces 13 101 10 [1,9,0,0,5,6,0,2,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step113455
  decide +kernel

theorem step113456 : Forces 13 101 11 [1,0,9,0,5,6,0,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step113457 : Forces 13 101 11 [1,10,9,0,5,6,0,2,0,8,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step113458 : Forces 13 101 11 [1,0,9,10,5,6,0,2,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step113459 : Forces 13 101 11 [1,0,9,0,5,6,10,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step113460 : Forces 13 101 11 [1,0,9,0,5,6,0,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60830 : Forces 13 101 10 [1,0,9,0,5,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113457⟩, True.intro⟩, step113458⟩, True.intro⟩, True.intro⟩, step113459⟩, True.intro⟩, step113460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60831 : Forces 13 101 10 [1,0,0,9,5,6,0,2,0,8,4,3] [] Required := by
  refine priced 61 [(1,p 0xc98941524e610728839069a3082),(3,p 0xc98941524e61072883906962882),(1,p 0xc98941324e61072883906962882),(1,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step60832 : Forces 13 101 10 [1,0,0,0,5,6,9,2,0,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step60833 : Forces 13 101 10 [1,0,0,0,5,6,0,2,9,8,4,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step28386 : Forces 13 101 9 [1,0,0,0,5,6,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step60828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60829⟩, step60830⟩, step60831⟩, True.intro⟩, True.intro⟩, step60832⟩, True.intro⟩, step60833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13001 : Forces 13 101 8 [1,0,0,0,5,6,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step28380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28381⟩, step28382⟩, step28383⟩, True.intro⟩, True.intro⟩, step28384⟩, True.intro⟩, step28385⟩, step28386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5996 : Forces 13 101 7 [1,0,0,0,5,6,0,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13001
  decide +kernel

theorem step5997 : Forces 13 101 7 [1,0,0,0,5,0,6,2,0,0,4,3] [] Required := by
  refine priced 9998 [(34,p 0x659312818939320c5227962882),(656,p 0x659312818939320c5226962882),(34,p 0x659312816939320c5226962882),(310,p 0x32992941120c51648e1882),(138,p 0x629418c61238a1082),(207,p 0x1238a1082),(1138,p 0x38a1082)] ?_
  decide +kernel

theorem step5998 : Forces 13 101 7 [1,0,0,0,5,0,0,2,6,0,4,3] [] Required := by
  refine priced 40 [(1,p 0x64c524629065524c51e6962882),(2,p 0x64c52462904d324c51a6962882),(1,p 0x64c52462904d320c51a5962882)] ?_
  decide +kernel

theorem step28387 : Forces 13 101 9 [1,0,0,0,5,0,0,2,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step181192 : Forces 13 101 12 [1,8,0,0,5,0,0,2,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step181193 : Forces 13 101 12 [1,8,11,0,5,0,0,2,0,6,4,3] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step181194 : Forces 13 101 12 [1,8,0,11,5,0,0,2,0,6,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98941544831431882c518828c2),(1,p 0x1134631418c6)] ?_
  decide +kernel

theorem step269043 : Forces 13 101 13 [1,8,0,0,5,11,0,2,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408666 : Forces 13 101 15 [1,8,12,0,5,11,0,2,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step434101 : Forces 13 101 16 [1,8,12,14,5,11,0,2,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434102 : Forces 13 101 16 [1,8,12,14,5,11,15,2,0,6,4,3] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step434103 : Forces 13 101 16 [1,8,12,14,5,11,0,2,15,6,4,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step408667 : Forces 13 101 15 [1,8,12,14,5,11,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step434101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434102⟩, True.intro⟩, step434103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408668 : Forces 13 101 15 [1,8,12,0,5,11,14,2,0,6,4,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step408669 : Forces 13 101 15 [1,8,12,0,5,11,0,2,14,6,4,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step358490 : Forces 13 101 14 [1,8,12,0,5,11,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step408666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408667⟩, True.intro⟩, True.intro⟩, step408668⟩, True.intro⟩, step408669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269044 : Forces 13 101 13 [1,8,12,0,5,11,0,2,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step358490
  decide +kernel

theorem step269045 : Forces 13 101 13 [1,8,0,12,5,11,0,2,0,6,4,3] [] Required := by
  refine priced 10000 [(556,p 0x3262504c839841ca2c518828c2),(555,p 0x3262504c839841ca2c418820c2),(1111,p 0x839c18c6)] ?_
  decide +kernel

theorem step269046 : Forces 13 101 13 [1,8,0,0,5,11,12,2,0,6,4,3] [] Required := by
  refine priced 9 [(1,p 0x19312812938d24418820c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step269047 : Forces 13 101 13 [1,8,0,0,5,11,0,2,12,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step181195 : Forces 13 101 12 [1,8,0,0,5,11,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step269043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269044⟩, step269045⟩, True.intro⟩, True.intro⟩, step269046⟩, True.intro⟩, step269047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181196 : Forces 13 101 12 [1,8,0,0,5,0,11,2,0,6,4,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step181197 : Forces 13 101 12 [1,8,0,0,5,0,0,2,11,6,4,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step113461 : Forces 13 101 11 [1,8,0,0,5,0,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step181192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181193⟩, step181194⟩, True.intro⟩, step181195⟩, step181196⟩, True.intro⟩, step181197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60834 : Forces 13 101 10 [1,8,0,0,5,0,0,2,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step113461
  decide +kernel

theorem step28388 : Forces 13 101 9 [1,8,0,0,5,0,0,2,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step60834
  decide +kernel

theorem step28389 : Forces 13 101 9 [1,0,8,0,5,0,0,2,0,6,4,3] [] Required := by
  refine priced 10003 [(526,p 0x1931282a890628d1883162882),(527,p 0x19312826890628d1483122082),(263,p 0x89a318a10840e1882),(789,p 0x89a318a10840a1082)] ?_
  decide +kernel

theorem step28390 : Forces 13 101 9 [1,0,0,8,5,0,0,2,0,6,4,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step28391 : Forces 13 101 9 [1,0,0,0,5,8,0,2,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step28392 : Forces 13 101 9 [1,0,0,0,5,0,8,2,0,6,4,3] [] Required := by
  refine collision 6 8 9 11 10 ?_
  decide +kernel

theorem step28393 : Forces 13 101 9 [1,0,0,0,5,0,0,2,8,6,4,3] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step13002 : Forces 13 101 8 [1,0,0,0,5,0,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step28387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28388⟩, step28389⟩, step28390⟩, True.intro⟩, step28391⟩, step28392⟩, True.intro⟩, step28393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5999 : Forces 13 101 7 [1,0,0,0,5,0,0,2,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step13002
  decide +kernel

theorem step2286 : Forces 13 101 6 [1,0,0,0,5,0,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step5992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5993⟩, step5994⟩, step5995⟩, True.intro⟩, step5996⟩, step5997⟩, True.intro⟩, step5998⟩, step5999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6000 : Forces 13 101 7 [1,0,0,0,0,5,0,2,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step6001 : Forces 13 101 7 [1,6,0,0,0,5,0,2,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step28394 : Forces 13 101 9 [1,0,6,0,0,5,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step113462 : Forces 13 101 11 [1,8,6,0,0,5,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step181198 : Forces 13 101 12 [1,8,6,10,0,5,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step181199 : Forces 13 101 12 [1,8,6,10,11,5,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step181200 : Forces 13 101 12 [1,8,6,10,0,5,11,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step269048 : Forces 13 101 13 [1,8,6,10,0,5,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step269049 : Forces 13 101 13 [1,8,6,10,12,5,0,2,11,0,4,3] [] Required := by
  refine priced 9999 [(1111,p 0x64c52462904c939849ca)] ?_
  decide +kernel

theorem step269050 : Forces 13 101 13 [1,8,6,10,0,5,12,2,11,0,4,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step269051 : Forces 13 101 13 [1,8,6,10,0,5,0,2,11,12,4,3] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step181201 : Forces 13 101 12 [1,8,6,10,0,5,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step269048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269049⟩, True.intro⟩, step269050⟩, True.intro⟩, True.intro⟩, step269051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181202 : Forces 13 101 12 [1,8,6,10,0,5,0,2,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step113463 : Forces 13 101 11 [1,8,6,10,0,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181199⟩, True.intro⟩, step181200⟩, True.intro⟩, step181201⟩, step181202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113464 : Forces 13 101 11 [1,8,6,0,10,5,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step113465 : Forces 13 101 11 [1,8,6,0,0,5,10,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step113466 : Forces 13 101 11 [1,8,6,0,0,5,0,2,10,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a41324e62268c41852082902),(1,p 0x19314918a41324e62268c41842082102),(1,p 0x5a944483986922106)] ?_
  decide +kernel

theorem step113467 : Forces 13 101 11 [1,8,6,0,0,5,0,2,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step60835 : Forces 13 101 10 [1,8,6,0,0,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113463⟩, step113464⟩, True.intro⟩, step113465⟩, True.intro⟩, step113466⟩, step113467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28395 : Forces 13 101 9 [1,8,6,0,0,5,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step60835
  decide +kernel

theorem step28396 : Forces 13 101 9 [1,0,6,8,0,5,0,2,0,0,4,3] [] Required := by
  refine priced 10002 [(204,p 0x32c98941324e622394818a3162882),(612,p 0x32c98941324e622314818a3122082),(204,p 0x32a92941120e61a314814a3122082),(511,p 0x194c94a0890730d14a4122082),(102,p 0x194c94a0890730d14a40e1882)] ?_
  decide +kernel

theorem step60836 : Forces 13 101 10 [1,0,6,0,8,5,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step181203 : Forces 13 101 12 [1,9,6,0,8,5,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step181204 : Forces 13 101 12 [1,9,6,11,8,5,0,2,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step181205 : Forces 13 101 12 [1,9,6,0,8,5,11,2,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step181206 : Forces 13 101 12 [1,9,6,0,8,5,0,2,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step181207 : Forces 13 101 12 [1,9,6,0,8,5,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step113468 : Forces 13 101 11 [1,9,6,0,8,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181204⟩, True.intro⟩, True.intro⟩, step181205⟩, True.intro⟩, step181206⟩, step181207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60837 : Forces 13 101 10 [1,9,6,0,8,5,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step113468
  decide +kernel

theorem step60838 : Forces 13 101 10 [1,0,6,9,8,5,0,2,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step60839 : Forces 13 101 10 [1,0,6,0,8,5,9,2,0,0,4,3] [] Required := by
  refine priced 10003 [(435,p 0x1964c4a0624e312612929120831a3082),(652,p 0x32992940b10830e1882),(217,p 0x32992940910830e1882),(218,p 0x2e992940910830e1882),(217,p 0xba64a5010840e1882)] ?_
  decide +kernel

theorem step60840 : Forces 13 101 10 [1,0,6,0,8,5,0,2,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step60841 : Forces 13 101 10 [1,0,6,0,8,5,0,2,0,9,4,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step28397 : Forces 13 101 9 [1,0,6,0,8,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60837⟩, True.intro⟩, step60838⟩, True.intro⟩, True.intro⟩, step60839⟩, True.intro⟩, step60840⟩, step60841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28398 : Forces 13 101 9 [1,0,6,0,0,5,8,2,0,0,4,3] [] Required := by
  refine priced 10002 [(404,p 0x32c98940c49c624c4d120831a3082),(278,p 0x194c94a04a4e34b1083122082),(154,p 0x194c94a04a4e34b10830e1882),(334,p 0xca64a5034b10830e1882),(97,p 0x32992940d14840e1882),(56,p 0x32992940d10840e1882),(376,p 0x32992940b10840e1882),(56,p 0x2a992940b10840e1882)] ?_
  decide +kernel

theorem step28399 : Forces 13 101 9 [1,0,6,0,0,5,0,2,8,0,4,3] [] Required := by
  refine priced 10000 [(1111,p 0x32629231482649cc44d1883122082),(556,p 0x41ce2c910830e1882)] ?_
  decide +kernel

theorem step28400 : Forces 13 101 9 [1,0,6,0,0,5,0,2,0,8,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1931282641cc44d1883122082),(834,p 0x1325282241cc34b10830e1882),(416,p 0x4c94a041ce34910830e1882)] ?_
  decide +kernel

theorem step13003 : Forces 13 101 8 [1,0,6,0,0,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step28394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28395⟩, True.intro⟩, step28396⟩, step28397⟩, True.intro⟩, step28398⟩, True.intro⟩, step28399⟩, step28400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6002 : Forces 13 101 7 [1,0,6,0,0,5,0,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13003
  decide +kernel

end Pure13L101
