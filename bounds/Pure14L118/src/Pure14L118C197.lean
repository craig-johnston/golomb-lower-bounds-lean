import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6910 : Forces 14 118 9 [1,3,0,0,5,0,0,0,0,0,6,7,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6baa990628f34518828c2),(2,p 0xdaaaa688e628d24418820c2),(2,p 0xaa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step6911 : Forces 14 118 9 [1,3,8,0,5,0,0,0,0,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x154d13c63182108)] ?_
  decide +kernel

theorem step6912 : Forces 14 118 9 [1,3,0,8,5,0,0,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step6913 : Forces 14 118 9 [1,3,0,0,5,8,0,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step27430 : Forces 14 118 11 [1,3,0,0,5,0,8,0,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27431 : Forces 14 118 11 [1,3,10,0,5,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step27432 : Forces 14 118 11 [1,3,0,10,5,0,8,0,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step27433 : Forces 14 118 11 [1,3,0,0,5,10,8,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step50602 : Forces 14 118 12 [1,3,0,0,5,0,8,10,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50603 : Forces 14 118 12 [1,3,11,0,5,0,8,10,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step89188 : Forces 14 118 13 [1,3,0,11,5,0,8,10,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step89189 : Forces 14 118 13 [1,3,12,11,5,0,8,10,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89190 : Forces 14 118 13 [1,3,0,11,5,12,8,10,0,0,6,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x1b5c94a04a4e2c418820c2),(1428,p 0x2a4a52),(1429,p 0x4a52)] ?_
  decide +kernel

theorem step161153 : Forces 14 118 15 [1,3,0,11,5,0,8,10,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161154 : Forces 14 118 15 [1,3,14,11,5,0,8,10,12,0,6,7,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step161155 : Forces 14 118 15 [1,3,0,11,5,14,8,10,12,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step161156 : Forces 14 118 15 [1,3,0,11,5,0,8,10,12,14,6,7,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step134022 : Forces 14 118 14 [1,3,0,11,5,0,8,10,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step161153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161154⟩, True.intro⟩, True.intro⟩, step161155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89191 : Forces 14 118 13 [1,3,0,11,5,0,8,10,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134022
  decide +kernel

theorem step89192 : Forces 14 118 13 [1,3,0,11,5,0,8,10,0,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step50604 : Forces 14 118 12 [1,3,0,11,5,0,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step89188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89189⟩, True.intro⟩, True.intro⟩, step89190⟩, True.intro⟩, True.intro⟩, step89191⟩, step89192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50605 : Forces 14 118 12 [1,3,0,0,5,11,8,10,0,0,6,7,2] [] Required := by
  refine priced 10001 [(667,p 0x6d5252812938d1c318818c2),(2666,p 0x2e992940b1c318818c2),(1334,p 0x5494a42908)] ?_
  decide +kernel

theorem step89193 : Forces 14 118 13 [1,3,0,0,5,0,8,10,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89194 : Forces 14 118 13 [1,3,12,0,5,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161157 : Forces 14 118 15 [1,3,0,12,5,0,8,10,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161158 : Forces 14 118 15 [1,3,14,12,5,0,8,10,11,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step180876 : Forces 14 118 17 [1,3,0,12,5,14,8,10,11,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180877 : Forces 14 118 17 [1,3,16,12,5,14,8,10,11,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 32 ?_
  decide +kernel

theorem step180878 : Forces 14 118 17 [1,3,0,12,5,14,8,10,11,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173845 : Forces 14 118 16 [1,3,0,12,5,14,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step180876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161159 : Forces 14 118 15 [1,3,0,12,5,14,8,10,11,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173845
  decide +kernel

theorem step161160 : Forces 14 118 15 [1,3,0,12,5,0,8,10,11,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134023 : Forces 14 118 14 [1,3,0,12,5,0,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step161157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161158⟩, True.intro⟩, True.intro⟩, step161159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89195 : Forces 14 118 13 [1,3,0,12,5,0,8,10,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134023
  decide +kernel

theorem step89196 : Forces 14 118 13 [1,3,0,0,5,12,8,10,11,0,6,7,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step89197 : Forces 14 118 13 [1,3,0,0,5,0,8,10,11,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step50606 : Forces 14 118 12 [1,3,0,0,5,0,8,10,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step89193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89194⟩, step89195⟩, True.intro⟩, step89196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50607 : Forces 14 118 12 [1,3,0,0,5,0,8,10,0,11,6,7,2] [] Required := by
  refine priced 10002 [(667,p 0xd96940a49c990628f2c518828c2),(666,p 0x5494a078e628b1c318818c2),(667,p 0x94a468c628b1c318818c2)] ?_
  decide +kernel

theorem step27434 : Forces 14 118 11 [1,3,0,0,5,0,8,10,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step50602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50603⟩, step50604⟩, True.intro⟩, step50605⟩, True.intro⟩, True.intro⟩, step50606⟩, step50607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50608 : Forces 14 118 12 [1,3,0,0,5,0,8,0,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50609 : Forces 14 118 12 [1,3,11,0,5,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step89198 : Forces 14 118 13 [1,3,0,11,5,0,8,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step89199 : Forces 14 118 13 [1,3,12,11,5,0,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89200 : Forces 14 118 13 [1,3,0,11,5,12,8,0,10,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step161161 : Forces 14 118 15 [1,3,0,11,5,0,8,12,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161162 : Forces 14 118 15 [1,3,14,11,5,0,8,12,10,0,6,7,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step161163 : Forces 14 118 15 [1,3,0,11,5,14,8,12,10,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step161164 : Forces 14 118 15 [1,3,0,11,5,0,8,12,10,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step134024 : Forces 14 118 14 [1,3,0,11,5,0,8,12,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161162⟩, True.intro⟩, True.intro⟩, step161163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89201 : Forces 14 118 13 [1,3,0,11,5,0,8,12,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134024
  decide +kernel

theorem step89202 : Forces 14 118 13 [1,3,0,11,5,0,8,0,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step50610 : Forces 14 118 12 [1,3,0,11,5,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step89198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89199⟩, True.intro⟩, True.intro⟩, step89200⟩, True.intro⟩, step89201⟩, True.intro⟩, step89202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89203 : Forces 14 118 13 [1,3,0,0,5,11,8,0,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step89204 : Forces 14 118 13 [1,3,12,0,5,11,8,0,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89205 : Forces 14 118 13 [1,3,0,12,5,11,8,0,10,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step89206 : Forces 14 118 13 [1,3,0,0,5,11,8,12,10,0,6,7,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step89207 : Forces 14 118 13 [1,3,0,0,5,11,8,0,10,12,6,7,2] [] Required := by
  refine priced 10000 [(556,p 0x2e520e250612828f2c518828c2),(277,p 0x2a520e210610828f2c518828c2),(834,p 0x890838b1c318818c2)] ?_
  decide +kernel

theorem step50611 : Forces 14 118 12 [1,3,0,0,5,11,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step89203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89204⟩, step89205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89206⟩, True.intro⟩, step89207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89208 : Forces 14 118 13 [1,3,0,0,5,0,8,11,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89209 : Forces 14 118 13 [1,3,12,0,5,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161165 : Forces 14 118 15 [1,3,0,12,5,0,8,11,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161166 : Forces 14 118 15 [1,3,14,12,5,0,8,11,10,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step161167 : Forces 14 118 15 [1,3,0,12,5,14,8,11,10,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step161168 : Forces 14 118 15 [1,3,0,12,5,0,8,11,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134025 : Forces 14 118 14 [1,3,0,12,5,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161166⟩, True.intro⟩, True.intro⟩, step161167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89210 : Forces 14 118 13 [1,3,0,12,5,0,8,11,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134025
  decide +kernel

theorem step89211 : Forces 14 118 13 [1,3,0,0,5,12,8,11,10,0,6,7,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0x16a50b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step89212 : Forces 14 118 13 [1,3,0,0,5,0,8,11,10,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step50612 : Forces 14 118 12 [1,3,0,0,5,0,8,11,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step89208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89209⟩, step89210⟩, True.intro⟩, step89211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50613 : Forces 14 118 12 [1,3,0,0,5,0,8,0,10,11,6,7,2] [] Required := by
  refine priced 10000 [(294,p 0x5ca41c990628f34518828c2),(294,p 0x5ca41c990628f2c518828c2),(294,p 0x54a41c890628d2c518828c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step27435 : Forces 14 118 11 [1,3,0,0,5,0,8,0,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step50608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50609⟩, step50610⟩, True.intro⟩, step50611⟩, True.intro⟩, step50612⟩, True.intro⟩, step50613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27436 : Forces 14 118 11 [1,3,0,0,5,0,8,0,0,10,6,7,2] [] Required := by
  refine priced 10000 [(833,p 0x1b54a41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step14420 : Forces 14 118 10 [1,3,0,0,5,0,8,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step27430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27431⟩, step27432⟩, True.intro⟩, step27433⟩, True.intro⟩, step27434⟩, step27435⟩, step27436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6914 : Forces 14 118 9 [1,3,0,0,5,0,8,0,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14420
  decide +kernel

theorem step27437 : Forces 14 118 11 [1,3,0,0,5,0,0,8,0,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step27438 : Forces 14 118 11 [1,3,10,0,5,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step27439 : Forces 14 118 11 [1,3,0,10,5,0,0,8,0,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step27440 : Forces 14 118 11 [1,3,0,0,5,10,0,8,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step50614 : Forces 14 118 12 [1,3,0,0,5,0,10,8,0,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step50615 : Forces 14 118 12 [1,3,11,0,5,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step89213 : Forces 14 118 13 [1,3,0,11,5,0,10,8,0,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step89214 : Forces 14 118 13 [1,3,12,11,5,0,10,8,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89215 : Forces 14 118 13 [1,3,0,11,5,12,10,8,0,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xba64a501c318818c2),(3334,p 0x2a4a52)] ?_
  decide +kernel

theorem step161169 : Forces 14 118 15 [1,3,0,11,5,0,10,8,12,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161170 : Forces 14 118 15 [1,3,14,11,5,0,10,8,12,0,6,7,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step161171 : Forces 14 118 15 [1,3,0,11,5,14,10,8,12,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step161172 : Forces 14 118 15 [1,3,0,11,5,0,10,8,12,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step134026 : Forces 14 118 14 [1,3,0,11,5,0,10,8,12,0,6,7,2] [] Required := by
  refine splitGap ?_ step161169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161170⟩, True.intro⟩, True.intro⟩, step161171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89216 : Forces 14 118 13 [1,3,0,11,5,0,10,8,12,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134026
  decide +kernel

theorem step89217 : Forces 14 118 13 [1,3,0,11,5,0,10,8,0,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step50616 : Forces 14 118 12 [1,3,0,11,5,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step89213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89214⟩, True.intro⟩, True.intro⟩, step89215⟩, True.intro⟩, True.intro⟩, step89216⟩, step89217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50617 : Forces 14 118 12 [1,3,0,0,5,11,10,8,0,0,6,7,2] [] Required := by
  refine priced 10001 [(667,p 0x6d5252812938d1c318818c2),(2666,p 0x2e992940b1c318818c2),(1334,p 0x5494a42908)] ?_
  decide +kernel

theorem step89218 : Forces 14 118 13 [1,3,0,0,5,0,10,8,11,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89219 : Forces 14 118 13 [1,3,12,0,5,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161173 : Forces 14 118 15 [1,3,0,12,5,0,10,8,11,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161174 : Forces 14 118 15 [1,3,14,12,5,0,10,8,11,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step161175 : Forces 14 118 15 [1,3,0,12,5,14,10,8,11,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161176 : Forces 14 118 15 [1,3,0,12,5,0,10,8,11,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134027 : Forces 14 118 14 [1,3,0,12,5,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step161173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161174⟩, True.intro⟩, True.intro⟩, step161175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89220 : Forces 14 118 13 [1,3,0,12,5,0,10,8,11,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134027
  decide +kernel

theorem step89221 : Forces 14 118 13 [1,3,0,0,5,12,10,8,11,0,6,7,2] [] Required := by
  refine priced 10006 [(455,p 0x366a92354816a39134518828c2),(1818,p 0x16a50b1c318818c2),(909,p 0x2108)] ?_
  decide +kernel

theorem step89222 : Forces 14 118 13 [1,3,0,0,5,0,10,8,11,12,6,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step50618 : Forces 14 118 12 [1,3,0,0,5,0,10,8,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step89218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89219⟩, step89220⟩, True.intro⟩, step89221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50619 : Forces 14 118 12 [1,3,0,0,5,0,10,8,0,11,6,7,2] [] Required := by
  refine priced 10004 [(556,p 0xd96940a49c890628f2c518828c2),(1111,p 0x5494a078c628b1c318818c2),(277,p 0x94a468c628b1c318818c2),(834,p 0x12948d18c51618c6)] ?_
  decide +kernel

theorem step27441 : Forces 14 118 11 [1,3,0,0,5,0,10,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step50614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50615⟩, step50616⟩, True.intro⟩, step50617⟩, True.intro⟩, True.intro⟩, step50618⟩, step50619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50620 : Forces 14 118 12 [1,3,0,0,5,0,0,8,10,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step50621 : Forces 14 118 12 [1,3,11,0,5,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step89223 : Forces 14 118 13 [1,3,0,11,5,0,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step89224 : Forces 14 118 13 [1,3,12,11,5,0,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89225 : Forces 14 118 13 [1,3,0,11,5,12,0,8,10,0,6,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step161177 : Forces 14 118 15 [1,3,0,11,5,0,12,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161178 : Forces 14 118 15 [1,3,14,11,5,0,12,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step161179 : Forces 14 118 15 [1,3,0,11,5,14,12,8,10,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step161180 : Forces 14 118 15 [1,3,0,11,5,0,12,8,10,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step134028 : Forces 14 118 14 [1,3,0,11,5,0,12,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161178⟩, True.intro⟩, True.intro⟩, step161179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89226 : Forces 14 118 13 [1,3,0,11,5,0,12,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134028
  decide +kernel

theorem step89227 : Forces 14 118 13 [1,3,0,11,5,0,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50622 : Forces 14 118 12 [1,3,0,11,5,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step89223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89224⟩, True.intro⟩, True.intro⟩, step89225⟩, step89226⟩, True.intro⟩, True.intro⟩, step89227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89228 : Forces 14 118 13 [1,3,0,0,5,11,0,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step89229 : Forces 14 118 13 [1,3,12,0,5,11,0,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89230 : Forces 14 118 13 [1,3,0,12,5,11,0,8,10,0,6,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step89231 : Forces 14 118 13 [1,3,0,0,5,11,12,8,10,0,6,7,2] [] Required := by
  refine priced 10006 [(556,p 0x366a92354816a39134618830c2),(1111,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step89232 : Forces 14 118 13 [1,3,0,0,5,11,0,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50623 : Forces 14 118 12 [1,3,0,0,5,11,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step89228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89229⟩, step89230⟩, True.intro⟩, True.intro⟩, step89231⟩, True.intro⟩, True.intro⟩, step89232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89233 : Forces 14 118 13 [1,3,0,0,5,0,11,8,10,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89234 : Forces 14 118 13 [1,3,12,0,5,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161181 : Forces 14 118 15 [1,3,0,12,5,0,11,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161182 : Forces 14 118 15 [1,3,14,12,5,0,11,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step161183 : Forces 14 118 15 [1,3,0,12,5,14,11,8,10,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step161184 : Forces 14 118 15 [1,3,0,12,5,0,11,8,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134029 : Forces 14 118 14 [1,3,0,12,5,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161182⟩, True.intro⟩, True.intro⟩, step161183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89235 : Forces 14 118 13 [1,3,0,12,5,0,11,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134029
  decide +kernel

theorem step161185 : Forces 14 118 15 [1,3,0,0,5,12,11,8,10,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161186 : Forces 14 118 15 [1,3,14,0,5,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step161187 : Forces 14 118 15 [1,3,0,14,5,12,11,8,10,0,6,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step161188 : Forces 14 118 15 [1,3,0,0,5,12,11,8,10,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134030 : Forces 14 118 14 [1,3,0,0,5,12,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step161185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161186⟩, step161187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89236 : Forces 14 118 13 [1,3,0,0,5,12,11,8,10,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134030
  decide +kernel

theorem step89237 : Forces 14 118 13 [1,3,0,0,5,0,11,8,10,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50624 : Forces 14 118 12 [1,3,0,0,5,0,11,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step89233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89234⟩, step89235⟩, True.intro⟩, step89236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50625 : Forces 14 118 12 [1,3,0,0,5,0,0,8,10,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step27442 : Forces 14 118 11 [1,3,0,0,5,0,0,8,10,0,6,7,2] [] Required := by
  refine splitGap ?_ step50620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50621⟩, step50622⟩, True.intro⟩, step50623⟩, step50624⟩, True.intro⟩, True.intro⟩, step50625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27443 : Forces 14 118 11 [1,3,0,0,5,0,0,8,0,10,6,7,2] [] Required := by
  refine priced 10001 [(625,p 0x1b2d282a890628f2c518828c2),(208,p 0x17292826890628d2c518828c2),(209,p 0x1525282288e628d1c318818c2),(625,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step14421 : Forces 14 118 10 [1,3,0,0,5,0,0,8,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step27437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27438⟩, step27439⟩, True.intro⟩, step27440⟩, step27441⟩, True.intro⟩, step27442⟩, step27443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6915 : Forces 14 118 9 [1,3,0,0,5,0,0,8,0,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14421
  decide +kernel

theorem step27444 : Forces 14 118 11 [1,3,0,0,5,0,0,0,8,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step27445 : Forces 14 118 11 [1,3,10,0,5,0,0,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step27446 : Forces 14 118 11 [1,3,0,10,5,0,0,0,8,0,6,7,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step27447 : Forces 14 118 11 [1,3,0,0,5,10,0,0,8,0,6,7,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step50626 : Forces 14 118 12 [1,3,0,0,5,0,10,0,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step50627 : Forces 14 118 12 [1,3,11,0,5,0,10,0,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step89238 : Forces 14 118 13 [1,3,0,11,5,0,10,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step89239 : Forces 14 118 13 [1,3,12,11,5,0,10,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89240 : Forces 14 118 13 [1,3,0,11,5,12,10,0,8,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step161189 : Forces 14 118 15 [1,3,0,11,5,0,10,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161190 : Forces 14 118 15 [1,3,14,11,5,0,10,12,8,0,6,7,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step161191 : Forces 14 118 15 [1,3,0,11,5,14,10,12,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step161192 : Forces 14 118 15 [1,3,0,11,5,0,10,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step134031 : Forces 14 118 14 [1,3,0,11,5,0,10,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161190⟩, True.intro⟩, True.intro⟩, step161191⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89241 : Forces 14 118 13 [1,3,0,11,5,0,10,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134031
  decide +kernel

theorem step89242 : Forces 14 118 13 [1,3,0,11,5,0,10,0,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step50628 : Forces 14 118 12 [1,3,0,11,5,0,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step89238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89239⟩, True.intro⟩, True.intro⟩, step89240⟩, True.intro⟩, step89241⟩, True.intro⟩, step89242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89243 : Forces 14 118 13 [1,3,0,0,5,11,10,0,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step89244 : Forces 14 118 13 [1,3,12,0,5,11,10,0,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89245 : Forces 14 118 13 [1,3,0,12,5,11,10,0,8,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x6cd524a928389418420a2c518828c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step161193 : Forces 14 118 15 [1,3,0,0,5,11,10,12,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161194 : Forces 14 118 15 [1,3,14,0,5,11,10,12,8,0,6,7,2] [] Required := by
  refine priced 16 [(1,p 0x1b354916a40a51c68a41852082902),(1,p 0x54a5242908),(2,p 0xa5282908),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step161195 : Forces 14 118 15 [1,3,0,14,5,11,10,12,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step161196 : Forces 14 118 15 [1,3,0,0,5,11,10,12,8,14,6,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step134032 : Forces 14 118 14 [1,3,0,0,5,11,10,12,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161194⟩, step161195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89246 : Forces 14 118 13 [1,3,0,0,5,11,10,12,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134032
  decide +kernel

theorem step89247 : Forces 14 118 13 [1,3,0,0,5,11,10,0,8,12,6,7,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step50629 : Forces 14 118 12 [1,3,0,0,5,11,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step89243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89244⟩, step89245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89246⟩, True.intro⟩, step89247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89248 : Forces 14 118 13 [1,3,0,0,5,0,10,11,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89249 : Forces 14 118 13 [1,3,12,0,5,0,10,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161197 : Forces 14 118 15 [1,3,0,12,5,0,10,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161198 : Forces 14 118 15 [1,3,14,12,5,0,10,11,8,0,6,7,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step161199 : Forces 14 118 15 [1,3,0,12,5,14,10,11,8,0,6,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step161200 : Forces 14 118 15 [1,3,0,12,5,0,10,11,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134033 : Forces 14 118 14 [1,3,0,12,5,0,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161198⟩, True.intro⟩, True.intro⟩, step161199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89250 : Forces 14 118 13 [1,3,0,12,5,0,10,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134033
  decide +kernel

theorem step161201 : Forces 14 118 15 [1,3,0,0,5,12,10,11,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161202 : Forces 14 118 15 [1,3,14,0,5,12,10,11,8,0,6,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step161203 : Forces 14 118 15 [1,3,0,14,5,12,10,11,8,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step161204 : Forces 14 118 15 [1,3,0,0,5,12,10,11,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134034 : Forces 14 118 14 [1,3,0,0,5,12,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161202⟩, step161203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89251 : Forces 14 118 13 [1,3,0,0,5,12,10,11,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134034
  decide +kernel

theorem step89252 : Forces 14 118 13 [1,3,0,0,5,0,10,11,8,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step50630 : Forces 14 118 12 [1,3,0,0,5,0,10,11,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step89248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89249⟩, step89250⟩, True.intro⟩, step89251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89252⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50631 : Forces 14 118 12 [1,3,0,0,5,0,10,0,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step27448 : Forces 14 118 11 [1,3,0,0,5,0,10,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step50626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50627⟩, step50628⟩, True.intro⟩, step50629⟩, True.intro⟩, step50630⟩, True.intro⟩, step50631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50632 : Forces 14 118 12 [1,3,0,0,5,0,0,10,8,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step50633 : Forces 14 118 12 [1,3,11,0,5,0,0,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step89253 : Forces 14 118 13 [1,3,0,11,5,0,0,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step89254 : Forces 14 118 13 [1,3,12,11,5,0,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89255 : Forces 14 118 13 [1,3,0,11,5,12,0,10,8,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b520992730839439c834518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step161205 : Forces 14 118 15 [1,3,0,11,5,0,12,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161206 : Forces 14 118 15 [1,3,14,11,5,0,12,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step161207 : Forces 14 118 15 [1,3,0,11,5,14,12,10,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step161208 : Forces 14 118 15 [1,3,0,11,5,0,12,10,8,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step134035 : Forces 14 118 14 [1,3,0,11,5,0,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161206⟩, True.intro⟩, True.intro⟩, step161207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89256 : Forces 14 118 13 [1,3,0,11,5,0,12,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134035
  decide +kernel

theorem step89257 : Forces 14 118 13 [1,3,0,11,5,0,0,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50634 : Forces 14 118 12 [1,3,0,11,5,0,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step89253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89254⟩, True.intro⟩, True.intro⟩, step89255⟩, step89256⟩, True.intro⟩, True.intro⟩, step89257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89258 : Forces 14 118 13 [1,3,0,0,5,11,0,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step89259 : Forces 14 118 13 [1,3,12,0,5,11,0,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step89260 : Forces 14 118 13 [1,3,0,12,5,11,0,10,8,0,6,7,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step161209 : Forces 14 118 15 [1,3,0,0,5,11,12,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161210 : Forces 14 118 15 [1,3,14,0,5,11,12,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step161211 : Forces 14 118 15 [1,3,0,14,5,11,12,10,8,0,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step161212 : Forces 14 118 15 [1,3,0,0,5,11,12,10,8,14,6,7,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step134036 : Forces 14 118 14 [1,3,0,0,5,11,12,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161210⟩, step161211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89261 : Forces 14 118 13 [1,3,0,0,5,11,12,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134036
  decide +kernel

theorem step89262 : Forces 14 118 13 [1,3,0,0,5,11,0,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50635 : Forces 14 118 12 [1,3,0,0,5,11,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step89258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89259⟩, step89260⟩, True.intro⟩, True.intro⟩, step89261⟩, True.intro⟩, True.intro⟩, step89262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89263 : Forces 14 118 13 [1,3,0,0,5,0,11,10,8,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step89264 : Forces 14 118 13 [1,3,12,0,5,0,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step161213 : Forces 14 118 15 [1,3,0,12,5,0,11,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step161214 : Forces 14 118 15 [1,3,14,12,5,0,11,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step180879 : Forces 14 118 17 [1,3,0,12,5,14,11,10,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180880 : Forces 14 118 17 [1,3,16,12,5,14,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step180881 : Forces 14 118 17 [1,3,0,12,5,14,11,10,8,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173846 : Forces 14 118 16 [1,3,0,12,5,14,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step180879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161215 : Forces 14 118 15 [1,3,0,12,5,14,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173846
  decide +kernel

theorem step161216 : Forces 14 118 15 [1,3,0,12,5,0,11,10,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134037 : Forces 14 118 14 [1,3,0,12,5,0,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161214⟩, True.intro⟩, True.intro⟩, step161215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89265 : Forces 14 118 13 [1,3,0,12,5,0,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134037
  decide +kernel

theorem step161217 : Forces 14 118 15 [1,3,0,0,5,12,11,10,8,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step161218 : Forces 14 118 15 [1,3,14,0,5,12,11,10,8,0,6,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step180882 : Forces 14 118 17 [1,3,0,14,5,12,11,10,8,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180883 : Forces 14 118 17 [1,3,16,14,5,12,11,10,8,0,6,7,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step180884 : Forces 14 118 17 [1,3,0,14,5,12,11,10,8,16,6,7,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step173847 : Forces 14 118 16 [1,3,0,14,5,12,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step180882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161219 : Forces 14 118 15 [1,3,0,14,5,12,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step173847
  decide +kernel

theorem step161220 : Forces 14 118 15 [1,3,0,0,5,12,11,10,8,14,6,7,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step134038 : Forces 14 118 14 [1,3,0,0,5,12,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step161217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161218⟩, step161219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89266 : Forces 14 118 13 [1,3,0,0,5,12,11,10,8,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step134038
  decide +kernel

theorem step89267 : Forces 14 118 13 [1,3,0,0,5,0,11,10,8,12,6,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step50636 : Forces 14 118 12 [1,3,0,0,5,0,11,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step89263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89264⟩, step89265⟩, True.intro⟩, step89266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50637 : Forces 14 118 12 [1,3,0,0,5,0,0,10,8,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step27449 : Forces 14 118 11 [1,3,0,0,5,0,0,10,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step50632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50633⟩, step50634⟩, True.intro⟩, step50635⟩, step50636⟩, True.intro⟩, True.intro⟩, step50637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27450 : Forces 14 118 11 [1,3,0,0,5,0,0,0,8,10,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step14422 : Forces 14 118 10 [1,3,0,0,5,0,0,0,8,0,6,7,2] [] Required := by
  refine splitGap ?_ step27444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27445⟩, step27446⟩, True.intro⟩, step27447⟩, step27448⟩, step27449⟩, True.intro⟩, step27450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6916 : Forces 14 118 9 [1,3,0,0,5,0,0,0,8,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step14422
  decide +kernel

theorem step6917 : Forces 14 118 9 [1,3,0,0,5,0,0,0,0,8,6,7,2] [] Required := by
  refine priced 33 [(3,p 0x36baa890628f2c518828c2),(1,p 0x269a278c628b1c318818c2),(1,p 0x268a278c62891c318818c2)] ?_
  decide +kernel

theorem step3065 : Forces 14 118 8 [1,3,0,0,5,0,0,0,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step6910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6911⟩, step6912⟩, True.intro⟩, step6913⟩, step6914⟩, step6915⟩, step6916⟩, step6917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3066 : Forces 14 118 8 [1,3,0,0,5,0,0,0,0,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa990628f34518828c2),(2,p 0x36daaaa688e628d24418820c2),(2,p 0x36aa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step3067 : Forces 14 118 8 [1,3,7,0,5,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b6d755344831468a41852082902),(1,p 0xcaa9a279a318a),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step3068 : Forces 14 118 8 [1,3,0,7,5,0,0,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(517,p 0x1b6db5d54c8314418834518828c2),(173,p 0x1b6db5d54c8314398834518828c2),(344,p 0x1b6d755344731439882c518828c2),(173,p 0x2d6b2689e318c),(172,p 0x2d6b264210)] ?_
  decide +kernel

theorem step14423 : Forces 14 118 10 [1,3,0,0,5,7,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step14424 : Forces 14 118 10 [1,3,9,0,5,7,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step14425 : Forces 14 118 10 [1,3,0,9,5,7,0,0,0,0,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xdb6daea92730939441c834618830c2)] ?_
  decide +kernel

theorem step27451 : Forces 14 118 11 [1,3,0,0,5,7,9,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step27452 : Forces 14 118 11 [1,3,10,0,5,7,9,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c84202108)] ?_
  decide +kernel

theorem step27453 : Forces 14 118 11 [1,3,0,10,5,7,9,0,0,0,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6db6d52907128308414420834518828c2)] ?_
  decide +kernel

theorem step27454 : Forces 14 118 11 [1,3,0,0,5,7,9,10,0,0,0,6,2] [] Required := by
  refine priced 9999 [(345,p 0x6db6cb4a0524e292612929134618830c2),(172,p 0x6db6ca4a0524e252612929134618830c2),(173,p 0xdb2a92940d24318818c2),(1034,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step27455 : Forces 14 118 11 [1,3,0,0,5,7,9,0,10,0,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x6db35492e520e290612829134618830c2),(1,p 0x6db35492e520e250612828f34618830c2),(3,p 0x1b5ca524990838b1c318818c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step50638 : Forces 14 118 12 [1,3,0,0,5,7,9,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step50639 : Forces 14 118 12 [1,3,11,0,5,7,9,0,0,10,0,6,2] [] Required := by
  refine priced 10002 [(455,p 0x366ad46d7290712830841478c41862083102),(454,p 0x366ad45d5250710830841468a41852082902),(2273,p 0x2d6b264210)] ?_
  decide +kernel

theorem step50640 : Forces 14 118 12 [1,3,0,11,5,7,9,0,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step50641 : Forces 14 118 12 [1,3,0,0,5,7,9,11,0,10,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x366ad46cb4a0524e252612929134618830c2),(1111,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step50642 : Forces 14 118 12 [1,3,0,0,5,7,9,0,11,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step50643 : Forces 14 118 12 [1,3,0,0,5,7,9,0,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step27456 : Forces 14 118 11 [1,3,0,0,5,7,9,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step50638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50639⟩, step50640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50641⟩, step50642⟩, True.intro⟩, step50643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27457 : Forces 14 118 11 [1,3,0,0,5,7,9,0,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step14426 : Forces 14 118 10 [1,3,0,0,5,7,9,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step27451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27452⟩, step27453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27454⟩, step27455⟩, step27456⟩, step27457⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
