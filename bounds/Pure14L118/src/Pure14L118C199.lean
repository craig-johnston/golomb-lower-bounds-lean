import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27479 : Forces 14 118 11 [1,3,0,0,5,7,0,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e610728f34518828c2),(2,p 0x6d555320e60e728d24418820c2),(2,p 0x2a9a688e73091c318818c2)] ?_
  decide +kernel

theorem step27480 : Forces 14 118 11 [1,3,10,0,5,7,0,0,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step27481 : Forces 14 118 11 [1,3,0,10,5,7,0,0,0,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step27482 : Forces 14 118 11 [1,3,0,0,5,7,10,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step50704 : Forces 14 118 12 [1,3,0,0,5,7,0,10,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step50705 : Forces 14 118 12 [1,3,11,0,5,7,0,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step50706 : Forces 14 118 12 [1,3,0,11,5,7,0,10,0,0,9,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0992730839441c834618830c2),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step50707 : Forces 14 118 12 [1,3,0,0,5,7,11,10,0,0,9,6,2] [] Required := by
  refine priced 10001 [(667,p 0x6d5252812938d1c318818c2),(2666,p 0x2e992940b1c318818c2),(1334,p 0x5494a42908)] ?_
  decide +kernel

theorem step134099 : Forces 14 118 14 [1,3,0,0,5,7,0,10,11,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134100 : Forces 14 118 14 [1,3,13,0,5,7,0,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134101 : Forces 14 118 14 [1,3,0,13,5,7,0,10,11,0,9,6,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0xa52841ce1c318818c2)] ?_
  decide +kernel

theorem step161261 : Forces 14 118 15 [1,3,0,0,5,7,13,10,11,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161262 : Forces 14 118 15 [1,3,14,0,5,7,13,10,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161263 : Forces 14 118 15 [1,3,0,14,5,7,13,10,11,0,9,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step161264 : Forces 14 118 15 [1,3,0,0,5,7,13,10,11,14,9,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step134102 : Forces 14 118 14 [1,3,0,0,5,7,13,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step161261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161262⟩, step161263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161265 : Forces 14 118 15 [1,3,0,0,5,7,0,10,11,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161266 : Forces 14 118 15 [1,3,14,0,5,7,0,10,11,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161267 : Forces 14 118 15 [1,3,0,14,5,7,0,10,11,13,9,6,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step161268 : Forces 14 118 15 [1,3,0,0,5,7,14,10,11,13,9,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step134103 : Forces 14 118 14 [1,3,0,0,5,7,0,10,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step161265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161266⟩, step161267⟩, True.intro⟩, True.intro⟩, step161268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89280 : Forces 14 118 13 [1,3,0,0,5,7,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step134099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134100⟩, step134101⟩, True.intro⟩, True.intro⟩, step134102⟩, True.intro⟩, True.intro⟩, step134103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50708 : Forces 14 118 12 [1,3,0,0,5,7,0,10,11,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step89280
  decide +kernel

theorem step50709 : Forces 14 118 12 [1,3,0,0,5,7,0,10,0,11,9,6,2] [] Required := by
  refine priced 10004 [(417,p 0xd9a941524e612728f34618830c2),(1250,p 0xa9294111ce60e728d1c318818c2),(416,p 0x25290e738b1c318818c2)] ?_
  decide +kernel

theorem step27483 : Forces 14 118 11 [1,3,0,0,5,7,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step50704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50705⟩, step50706⟩, True.intro⟩, True.intro⟩, step50707⟩, True.intro⟩, step50708⟩, step50709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50710 : Forces 14 118 12 [1,3,0,0,5,7,0,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step50711 : Forces 14 118 12 [1,3,11,0,5,7,0,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step50712 : Forces 14 118 12 [1,3,0,11,5,7,0,0,10,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step50713 : Forces 14 118 12 [1,3,0,0,5,7,11,0,10,0,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x5ca524990838d1c318818c2)] ?_
  decide +kernel

theorem step134104 : Forces 14 118 14 [1,3,0,0,5,7,0,11,10,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step134105 : Forces 14 118 14 [1,3,13,0,5,7,0,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step134106 : Forces 14 118 14 [1,3,0,13,5,7,0,11,10,0,9,6,2] [] Required := by
  refine priced 9998 [(556,p 0xd9aa48d520a92730939441c834618830c2),(277,p 0xd9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step161269 : Forces 14 118 15 [1,3,0,0,5,7,13,11,10,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161270 : Forces 14 118 15 [1,3,14,0,5,7,13,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161271 : Forces 14 118 15 [1,3,0,14,5,7,13,11,10,0,9,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520528e34618830c2),(416,p 0xd9aa48b520528e34618830c2)] ?_
  decide +kernel

theorem step161272 : Forces 14 118 15 [1,3,0,0,5,7,13,11,10,14,9,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step134107 : Forces 14 118 14 [1,3,0,0,5,7,13,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step161269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161270⟩, step161271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161273 : Forces 14 118 15 [1,3,0,0,5,7,0,11,10,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step161274 : Forces 14 118 15 [1,3,14,0,5,7,0,11,10,13,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161275 : Forces 14 118 15 [1,3,0,14,5,7,0,11,10,13,9,6,2] [] Required := by
  refine priced 9999 [(769,p 0xa92730939439c834618830c2),(257,p 0x39ce1c318818c2)] ?_
  decide +kernel

theorem step161276 : Forces 14 118 15 [1,3,0,0,5,7,14,11,10,13,9,6,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step134108 : Forces 14 118 14 [1,3,0,0,5,7,0,11,10,13,9,6,2] [] Required := by
  refine splitGap ?_ step161273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161274⟩, step161275⟩, True.intro⟩, True.intro⟩, step161276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89281 : Forces 14 118 13 [1,3,0,0,5,7,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step134104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134105⟩, step134106⟩, True.intro⟩, True.intro⟩, step134107⟩, True.intro⟩, True.intro⟩, step134108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50714 : Forces 14 118 12 [1,3,0,0,5,7,0,11,10,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step89281
  decide +kernel

theorem step50715 : Forces 14 118 12 [1,3,0,0,5,7,0,0,10,11,9,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6d524e612728f34618830c2),(953,p 0x4d11ce60e728d1c318818c2),(476,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step27484 : Forces 14 118 11 [1,3,0,0,5,7,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step50710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50711⟩, step50712⟩, True.intro⟩, True.intro⟩, step50713⟩, step50714⟩, True.intro⟩, step50715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27485 : Forces 14 118 11 [1,3,0,0,5,7,0,0,0,10,9,6,2] [] Required := by
  refine priced 10000 [(267,p 0x1b6d524e610728f34618830c2),(133,p 0x1b5d324e610728f34618830c2),(1333,p 0x154d11ce60e728d1c318818c2),(400,p 0xaa678e730b1c318818c2),(800,p 0x4210)] ?_
  decide +kernel

theorem step14430 : Forces 14 118 10 [1,3,0,0,5,7,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step27479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27480⟩, step27481⟩, True.intro⟩, True.intro⟩, step27482⟩, step27483⟩, step27484⟩, step27485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14431 : Forces 14 118 10 [1,3,0,0,5,0,7,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27486 : Forces 14 118 11 [1,3,9,0,5,0,7,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step27487 : Forces 14 118 11 [1,3,9,10,5,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step27488 : Forces 14 118 11 [1,3,9,0,5,10,7,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c84202108)] ?_
  decide +kernel

theorem step50716 : Forces 14 118 12 [1,3,9,0,5,0,7,10,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step50717 : Forces 14 118 12 [1,3,9,11,5,0,7,10,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step50718 : Forces 14 118 12 [1,3,9,0,5,11,7,10,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step161277 : Forces 14 118 15 [1,3,9,0,5,0,7,10,11,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step161278 : Forces 14 118 15 [1,3,9,14,5,0,7,10,11,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step161279 : Forces 14 118 15 [1,3,9,0,5,14,7,10,11,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step173848 : Forces 14 118 16 [1,3,9,0,5,0,7,10,11,14,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173849 : Forces 14 118 16 [1,3,9,15,5,0,7,10,11,14,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step180885 : Forces 14 118 17 [1,3,9,0,5,15,7,10,11,14,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180886 : Forces 14 118 17 [1,3,9,16,5,15,7,10,11,14,0,6,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step180887 : Forces 14 118 17 [1,3,9,0,5,15,7,10,11,14,16,6,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step173850 : Forces 14 118 16 [1,3,9,0,5,15,7,10,11,14,0,6,2] [] Required := by
  refine splitGap ?_ step180885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173851 : Forces 14 118 16 [1,3,9,0,5,0,7,10,11,14,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161280 : Forces 14 118 15 [1,3,9,0,5,0,7,10,11,14,0,6,2] [] Required := by
  refine splitGap ?_ step173848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173849⟩, True.intro⟩, step173850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173852 : Forces 14 118 16 [1,3,9,0,5,0,7,10,11,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step173853 : Forces 14 118 16 [1,3,9,15,5,0,7,10,11,0,14,6,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step173854 : Forces 14 118 16 [1,3,9,0,5,15,7,10,11,0,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180888 : Forces 14 118 17 [1,3,9,0,5,0,7,10,11,15,14,6,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step180889 : Forces 14 118 17 [1,3,9,16,5,0,7,10,11,15,14,6,2] [] Required := by
  refine collision 0 4 9 11 29 ?_
  decide +kernel

theorem step180890 : Forces 14 118 17 [1,3,9,0,5,16,7,10,11,15,14,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step173855 : Forces 14 118 16 [1,3,9,0,5,0,7,10,11,15,14,6,2] [] Required := by
  refine splitGap ?_ step180888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180889⟩, True.intro⟩, step180890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161281 : Forces 14 118 15 [1,3,9,0,5,0,7,10,11,0,14,6,2] [] Required := by
  refine splitGap ?_ step173852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173853⟩, True.intro⟩, step173854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134109 : Forces 14 118 14 [1,3,9,0,5,0,7,10,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step161277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161278⟩, True.intro⟩, step161279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161280⟩, step161281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89282 : Forces 14 118 13 [1,3,9,0,5,0,7,10,11,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134109
  decide +kernel

theorem step50719 : Forces 14 118 12 [1,3,9,0,5,0,7,10,11,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89282
  decide +kernel

theorem step50720 : Forces 14 118 12 [1,3,9,0,5,0,7,10,0,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step50721 : Forces 14 118 12 [1,3,9,0,5,0,7,10,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27489 : Forces 14 118 11 [1,3,9,0,5,0,7,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50717⟩, True.intro⟩, step50718⟩, True.intro⟩, True.intro⟩, step50719⟩, step50720⟩, step50721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50722 : Forces 14 118 12 [1,3,9,0,5,0,7,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step50723 : Forces 14 118 12 [1,3,9,11,5,0,7,0,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step50724 : Forces 14 118 12 [1,3,9,0,5,11,7,0,10,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290712830941478e41862083102),(666,p 0xc94a5084202108),(2667,p 0x5ca5284210)] ?_
  decide +kernel

theorem step161282 : Forces 14 118 15 [1,3,9,0,5,0,7,11,10,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step161283 : Forces 14 118 15 [1,3,9,14,5,0,7,11,10,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step161284 : Forces 14 118 15 [1,3,9,0,5,14,7,11,10,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step173856 : Forces 14 118 16 [1,3,9,0,5,0,7,11,10,14,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step173857 : Forces 14 118 16 [1,3,9,15,5,0,7,11,10,14,0,6,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step180891 : Forces 14 118 17 [1,3,9,0,5,15,7,11,10,14,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180892 : Forces 14 118 17 [1,3,9,16,5,15,7,11,10,14,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step180893 : Forces 14 118 17 [1,3,9,0,5,15,7,11,10,14,16,6,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step173858 : Forces 14 118 16 [1,3,9,0,5,15,7,11,10,14,0,6,2] [] Required := by
  refine splitGap ?_ step180891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173859 : Forces 14 118 16 [1,3,9,0,5,0,7,11,10,14,15,6,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step161285 : Forces 14 118 15 [1,3,9,0,5,0,7,11,10,14,0,6,2] [] Required := by
  refine splitGap ?_ step173856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173857⟩, True.intro⟩, step173858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173860 : Forces 14 118 16 [1,3,9,0,5,0,7,11,10,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step173861 : Forces 14 118 16 [1,3,9,15,5,0,7,11,10,0,14,6,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step173862 : Forces 14 118 16 [1,3,9,0,5,15,7,11,10,0,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180894 : Forces 14 118 17 [1,3,9,0,5,0,7,11,10,15,14,6,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step180895 : Forces 14 118 17 [1,3,9,16,5,0,7,11,10,15,14,6,2] [] Required := by
  refine collision 0 4 9 11 29 ?_
  decide +kernel

theorem step180896 : Forces 14 118 17 [1,3,9,0,5,16,7,11,10,15,14,6,2] [] Required := by
  refine collision 4 8 8 11 39 ?_
  decide +kernel

theorem step173863 : Forces 14 118 16 [1,3,9,0,5,0,7,11,10,15,14,6,2] [] Required := by
  refine splitGap ?_ step180894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180895⟩, True.intro⟩, step180896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161286 : Forces 14 118 15 [1,3,9,0,5,0,7,11,10,0,14,6,2] [] Required := by
  refine splitGap ?_ step173860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173861⟩, True.intro⟩, step173862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134110 : Forces 14 118 14 [1,3,9,0,5,0,7,11,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step161282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161283⟩, True.intro⟩, step161284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161285⟩, step161286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89283 : Forces 14 118 13 [1,3,9,0,5,0,7,11,10,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134110
  decide +kernel

theorem step50725 : Forces 14 118 12 [1,3,9,0,5,0,7,11,10,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89283
  decide +kernel

theorem step161287 : Forces 14 118 15 [1,3,9,0,5,0,7,0,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step161288 : Forces 14 118 15 [1,3,9,14,5,0,7,0,10,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step161289 : Forces 14 118 15 [1,3,9,0,5,14,7,0,10,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step161290 : Forces 14 118 15 [1,3,9,0,5,0,7,14,10,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step161291 : Forces 14 118 15 [1,3,9,0,5,0,7,0,10,11,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step134111 : Forces 14 118 14 [1,3,9,0,5,0,7,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step161287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161288⟩, True.intro⟩, step161289⟩, True.intro⟩, step161290⟩, True.intro⟩, True.intro⟩, step161291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89284 : Forces 14 118 13 [1,3,9,0,5,0,7,0,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134111
  decide +kernel

theorem step50726 : Forces 14 118 12 [1,3,9,0,5,0,7,0,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89284
  decide +kernel

theorem step161292 : Forces 14 118 15 [1,3,9,0,5,0,7,0,10,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step161293 : Forces 14 118 15 [1,3,9,14,5,0,7,0,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step161294 : Forces 14 118 15 [1,3,9,0,5,14,7,0,10,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step173864 : Forces 14 118 16 [1,3,9,0,5,0,7,14,10,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step173865 : Forces 14 118 16 [1,3,9,15,5,0,7,14,10,0,11,6,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step180897 : Forces 14 118 17 [1,3,9,0,5,15,7,14,10,0,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c78c41852082902),(2,p 0xd94a48a52068841842082102),(2,p 0xa5282108)] ?_
  decide +kernel

theorem step180898 : Forces 14 118 17 [1,3,9,16,5,15,7,14,10,0,11,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step180899 : Forces 14 118 17 [1,3,9,0,5,15,7,14,10,16,11,6,2] [] Required := by
  refine collision 4 7 9 11 27 ?_
  decide +kernel

theorem step173866 : Forces 14 118 16 [1,3,9,0,5,15,7,14,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step180897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180900 : Forces 14 118 17 [1,3,9,0,5,0,7,14,10,15,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step180901 : Forces 14 118 17 [1,3,9,16,5,0,7,14,10,15,11,6,2] [] Required := by
  refine collision 0 5 9 13 34 ?_
  decide +kernel

theorem step180902 : Forces 14 118 17 [1,3,9,0,5,16,7,14,10,15,11,6,2] [] Required := by
  refine collision 4 8 8 12 42 ?_
  decide +kernel

theorem step173867 : Forces 14 118 16 [1,3,9,0,5,0,7,14,10,15,11,6,2] [] Required := by
  refine splitGap ?_ step180900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180901⟩, True.intro⟩, step180902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161295 : Forces 14 118 15 [1,3,9,0,5,0,7,14,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step173864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173865⟩, True.intro⟩, step173866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161296 : Forces 14 118 15 [1,3,9,0,5,0,7,0,10,14,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step134112 : Forces 14 118 14 [1,3,9,0,5,0,7,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step161292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161293⟩, True.intro⟩, step161294⟩, True.intro⟩, step161295⟩, True.intro⟩, step161296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89285 : Forces 14 118 13 [1,3,9,0,5,0,7,0,10,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step134112
  decide +kernel

theorem step50727 : Forces 14 118 12 [1,3,9,0,5,0,7,0,10,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step89285
  decide +kernel

theorem step27490 : Forces 14 118 11 [1,3,9,0,5,0,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step50722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50723⟩, True.intro⟩, step50724⟩, True.intro⟩, step50725⟩, True.intro⟩, step50726⟩, step50727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50728 : Forces 14 118 12 [1,3,9,0,5,0,7,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step50729 : Forces 14 118 12 [1,3,9,11,5,0,7,0,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step50730 : Forces 14 118 12 [1,3,9,0,5,11,7,0,0,10,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad46d7290712830841478c41862083102),(454,p 0x366ad45d5250710830841468a41852082902),(2273,p 0x2d6b264210)] ?_
  decide +kernel

theorem step50731 : Forces 14 118 12 [1,3,9,0,5,0,7,11,0,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad45ca4a0524e44831468a41852082902),(2,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step161297 : Forces 14 118 15 [1,3,9,0,5,0,7,0,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step161298 : Forces 14 118 15 [1,3,9,14,5,0,7,0,11,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step161299 : Forces 14 118 15 [1,3,9,0,5,14,7,0,11,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step161300 : Forces 14 118 15 [1,3,9,0,5,0,7,14,11,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step161301 : Forces 14 118 15 [1,3,9,0,5,0,7,0,11,10,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step134113 : Forces 14 118 14 [1,3,9,0,5,0,7,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step161297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161298⟩, True.intro⟩, step161299⟩, True.intro⟩, step161300⟩, True.intro⟩, True.intro⟩, step161301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89286 : Forces 14 118 13 [1,3,9,0,5,0,7,0,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134113
  decide +kernel

theorem step50732 : Forces 14 118 12 [1,3,9,0,5,0,7,0,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89286
  decide +kernel

theorem step50733 : Forces 14 118 12 [1,3,9,0,5,0,7,0,0,10,11,6,2] [] Required := by
  refine priced 9999 [(312,p 0xcaa4a0e44831468a41852082902),(1,p 0xcaa4a0e44731458a41852082902),(312,p 0xbaa4a0e44731458a41852082902),(1562,p 0x2a990838f1cc5162106),(1250,p 0x264210)] ?_
  decide +kernel

theorem step27491 : Forces 14 118 11 [1,3,9,0,5,0,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step50728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50729⟩, True.intro⟩, step50730⟩, True.intro⟩, step50731⟩, step50732⟩, True.intro⟩, step50733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27492 : Forces 14 118 11 [1,3,9,0,5,0,7,0,0,0,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x36aa64a0e44731458a41852082902),(3,p 0x154c8420318c)] ?_
  decide +kernel

theorem step14432 : Forces 14 118 10 [1,3,9,0,5,0,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27487⟩, True.intro⟩, step27488⟩, True.intro⟩, step27489⟩, step27490⟩, step27491⟩, step27492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14433 : Forces 14 118 10 [1,3,0,9,5,0,7,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0xdb6dae520e4c831441882c518828c2),(371,p 0xdb6daa4a0e4c831439882c518828c2),(370,p 0xdb6baa4a0e44831439882c518828c2),(370,p 0x2d6b264210)] ?_
  decide +kernel

theorem step27493 : Forces 14 118 11 [1,3,0,0,5,9,7,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step27494 : Forces 14 118 11 [1,3,10,0,5,9,7,0,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step27495 : Forces 14 118 11 [1,3,0,10,5,9,7,0,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db6d52907128308414420834518828c2)] ?_
  decide +kernel

theorem step50734 : Forces 14 118 12 [1,3,0,0,5,9,7,10,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step50735 : Forces 14 118 12 [1,3,11,0,5,9,7,10,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step50736 : Forces 14 118 12 [1,3,0,11,5,9,7,10,0,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step50737 : Forces 14 118 12 [1,3,0,0,5,9,7,10,11,0,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step89287 : Forces 14 118 13 [1,3,0,0,5,9,7,10,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89288 : Forces 14 118 13 [1,3,12,0,5,9,7,10,0,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step89289 : Forces 14 118 13 [1,3,0,12,5,9,7,10,0,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step89290 : Forces 14 118 13 [1,3,0,0,5,9,7,10,12,11,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a86ad2356816b3913c718838c2),(953,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step89291 : Forces 14 118 13 [1,3,0,0,5,9,7,10,0,11,12,6,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step50738 : Forces 14 118 12 [1,3,0,0,5,9,7,10,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step89287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89288⟩, step89289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89290⟩, True.intro⟩, step89291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50739 : Forces 14 118 12 [1,3,0,0,5,9,7,10,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step27496 : Forces 14 118 11 [1,3,0,0,5,9,7,10,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step50734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50735⟩, step50736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50737⟩, step50738⟩, step50739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50740 : Forces 14 118 12 [1,3,0,0,5,9,7,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step50741 : Forces 14 118 12 [1,3,11,0,5,9,7,0,10,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step50742 : Forces 14 118 12 [1,3,0,11,5,9,7,0,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step50743 : Forces 14 118 12 [1,3,0,0,5,9,7,11,10,0,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step50744 : Forces 14 118 12 [1,3,0,0,5,9,7,0,10,11,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step89292 : Forces 14 118 13 [1,3,0,0,5,9,7,0,10,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step89293 : Forces 14 118 13 [1,3,12,0,5,9,7,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step89294 : Forces 14 118 13 [1,3,0,12,5,9,7,0,10,0,11,6,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step89295 : Forces 14 118 13 [1,3,0,0,5,9,7,12,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step89296 : Forces 14 118 13 [1,3,0,0,5,9,7,0,10,12,11,6,2] [] Required := by
  refine priced 10000 [(417,p 0x2a520e250612828f2c518828c2),(416,p 0x2a4a0e250610828f2c518828c2),(834,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step50745 : Forces 14 118 12 [1,3,0,0,5,9,7,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step89292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89293⟩, step89294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89295⟩, True.intro⟩, step89296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27497 : Forces 14 118 11 [1,3,0,0,5,9,7,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step50740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50741⟩, step50742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50743⟩, True.intro⟩, step50744⟩, step50745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50746 : Forces 14 118 12 [1,3,0,0,5,9,7,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step50747 : Forces 14 118 12 [1,3,11,0,5,9,7,0,0,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step50748 : Forces 14 118 12 [1,3,0,11,5,9,7,0,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step89297 : Forces 14 118 13 [1,3,0,0,5,9,7,11,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step89298 : Forces 14 118 13 [1,3,12,0,5,9,7,11,0,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step89299 : Forces 14 118 13 [1,3,0,12,5,9,7,11,0,10,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d96940a49c4a4c34518828c2),(1,p 0x366ad45ca4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step89300 : Forces 14 118 13 [1,3,0,0,5,9,7,11,12,10,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a86ad2356816b3913c718838c2),(953,p 0xd96b50b1c318818c2)] ?_
  decide +kernel

theorem step89301 : Forces 14 118 13 [1,3,0,0,5,9,7,11,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step50749 : Forces 14 118 12 [1,3,0,0,5,9,7,11,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step89297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89298⟩, step89299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89300⟩, True.intro⟩, step89301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50750 : Forces 14 118 12 [1,3,0,0,5,9,7,0,11,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step50751 : Forces 14 118 12 [1,3,0,0,5,9,7,0,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step27498 : Forces 14 118 11 [1,3,0,0,5,9,7,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step50746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50747⟩, step50748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50749⟩, step50750⟩, True.intro⟩, step50751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27499 : Forces 14 118 11 [1,3,0,0,5,9,7,0,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step14434 : Forces 14 118 10 [1,3,0,0,5,9,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27494⟩, step27495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27496⟩, step27497⟩, step27498⟩, step27499⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
