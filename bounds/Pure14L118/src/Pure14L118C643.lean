import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18688 : Forces 14 118 10 [1,7,0,0,5,0,3,0,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f34518828c2),(2,p 0x1b6d554941c88e628d24418820c2),(2,p 0x1b5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step35267 : Forces 14 118 11 [1,7,9,0,5,0,3,0,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step35268 : Forces 14 118 11 [1,7,9,10,5,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step35269 : Forces 14 118 11 [1,7,9,0,5,10,3,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(714,p 0x6db6d5290712830941478e41852082902),(357,p 0x1b5d54c841c2908),(358,p 0x1b5534c841c2108),(357,p 0x1b55344841c2108)] ?_
  decide +kernel

theorem step67071 : Forces 14 118 12 [1,7,9,0,5,0,3,10,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step67072 : Forces 14 118 12 [1,7,9,11,5,0,3,10,0,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step67073 : Forces 14 118 12 [1,7,9,0,5,11,3,10,0,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step113655 : Forces 14 118 13 [1,7,9,0,5,0,3,10,11,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step113656 : Forces 14 118 13 [1,7,9,12,5,0,3,10,11,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step113657 : Forces 14 118 13 [1,7,9,0,5,12,3,10,11,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step168382 : Forces 14 118 15 [1,7,9,0,5,0,3,10,11,12,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step168383 : Forces 14 118 15 [1,7,9,14,5,0,3,10,11,12,0,4,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step168384 : Forces 14 118 15 [1,7,9,0,5,14,3,10,11,12,0,4,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step168385 : Forces 14 118 15 [1,7,9,0,5,0,3,10,11,12,14,4,2] [] Required := by
  refine priced 20 [(2,p 0x4c831468a41852082902),(1,p 0x3c73142908)] ?_
  decide +kernel

theorem step150708 : Forces 14 118 14 [1,7,9,0,5,0,3,10,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step168382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168383⟩, True.intro⟩, step168384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113658 : Forces 14 118 13 [1,7,9,0,5,0,3,10,11,12,0,4,2] [] Required := by
  refine advance 6 8 ?_ step150708
  decide +kernel

theorem step113659 : Forces 14 118 13 [1,7,9,0,5,0,3,10,11,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step67074 : Forces 14 118 12 [1,7,9,0,5,0,3,10,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step113655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113656⟩, True.intro⟩, step113657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113658⟩, step113659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113660 : Forces 14 118 13 [1,7,9,0,5,0,3,10,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step113661 : Forces 14 118 13 [1,7,9,12,5,0,3,10,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step113662 : Forces 14 118 13 [1,7,9,0,5,12,3,10,0,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step168386 : Forces 14 118 15 [1,7,9,0,5,0,3,10,12,11,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step168387 : Forces 14 118 15 [1,7,9,14,5,0,3,10,12,11,0,4,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step168388 : Forces 14 118 15 [1,7,9,0,5,14,3,10,12,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step168389 : Forces 14 118 15 [1,7,9,0,5,0,3,10,12,11,14,4,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step150709 : Forces 14 118 14 [1,7,9,0,5,0,3,10,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step168386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168387⟩, True.intro⟩, step168388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113663 : Forces 14 118 13 [1,7,9,0,5,0,3,10,12,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step150709
  decide +kernel

theorem step113664 : Forces 14 118 13 [1,7,9,0,5,0,3,10,0,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step67075 : Forces 14 118 12 [1,7,9,0,5,0,3,10,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step113660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113661⟩, True.intro⟩, step113662⟩, True.intro⟩, True.intro⟩, step113663⟩, True.intro⟩, step113664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67076 : Forces 14 118 12 [1,7,9,0,5,0,3,10,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35270 : Forces 14 118 11 [1,7,9,0,5,0,3,10,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step67071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67072⟩, True.intro⟩, step67073⟩, True.intro⟩, True.intro⟩, step67074⟩, step67075⟩, step67076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67077 : Forces 14 118 12 [1,7,9,0,5,0,3,0,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step67078 : Forces 14 118 12 [1,7,9,11,5,0,3,0,10,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step67079 : Forces 14 118 12 [1,7,9,0,5,11,3,0,10,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step113665 : Forces 14 118 13 [1,7,9,0,5,0,3,11,10,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step113666 : Forces 14 118 13 [1,7,9,12,5,0,3,11,10,0,0,4,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step113667 : Forces 14 118 13 [1,7,9,0,5,12,3,11,10,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step113668 : Forces 14 118 13 [1,7,9,0,5,0,3,11,10,12,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step113669 : Forces 14 118 13 [1,7,9,0,5,0,3,11,10,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step67080 : Forces 14 118 12 [1,7,9,0,5,0,3,11,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step113665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113666⟩, True.intro⟩, step113667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113668⟩, step113669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67081 : Forces 14 118 12 [1,7,9,0,5,0,3,0,10,11,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435692a520e4c931478a41852082902),(2,p 0x366ad435692a520e4c831478a41852082902),(1,p 0x1b356a264a0e3c73142908)] ?_
  decide +kernel

theorem step67082 : Forces 14 118 12 [1,7,9,0,5,0,3,0,10,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35271 : Forces 14 118 11 [1,7,9,0,5,0,3,0,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step67077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67078⟩, True.intro⟩, step67079⟩, True.intro⟩, step67080⟩, True.intro⟩, step67081⟩, step67082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67083 : Forces 14 118 12 [1,7,9,0,5,0,3,0,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67084 : Forces 14 118 12 [1,7,9,11,5,0,3,0,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step67085 : Forces 14 118 12 [1,7,9,0,5,11,3,0,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step113670 : Forces 14 118 13 [1,7,9,0,5,0,3,11,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step113671 : Forces 14 118 13 [1,7,9,12,5,0,3,11,0,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step113672 : Forces 14 118 13 [1,7,9,0,5,12,3,11,0,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step150710 : Forces 14 118 14 [1,7,9,0,5,0,3,11,12,10,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step150711 : Forces 14 118 14 [1,7,9,13,5,0,3,11,12,10,0,4,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step150712 : Forces 14 118 14 [1,7,9,0,5,13,3,11,12,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step150713 : Forces 14 118 14 [1,7,9,0,5,0,3,11,12,10,13,4,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113673 : Forces 14 118 13 [1,7,9,0,5,0,3,11,12,10,0,4,2] [] Required := by
  refine splitGap ?_ step150710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150711⟩, True.intro⟩, step150712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113674 : Forces 14 118 13 [1,7,9,0,5,0,3,11,0,10,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step67086 : Forces 14 118 12 [1,7,9,0,5,0,3,11,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step113670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113671⟩, True.intro⟩, step113672⟩, True.intro⟩, True.intro⟩, step113673⟩, True.intro⟩, step113674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67087 : Forces 14 118 12 [1,7,9,0,5,0,3,0,11,10,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x366ad435692a520e4c831478a41852082902),(455,p 0x1b2d6a264a0e3c73142908)] ?_
  decide +kernel

theorem step67088 : Forces 14 118 12 [1,7,9,0,5,0,3,0,0,10,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35272 : Forces 14 118 11 [1,7,9,0,5,0,3,0,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step67083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67084⟩, True.intro⟩, step67085⟩, True.intro⟩, step67086⟩, step67087⟩, True.intro⟩, step67088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35273 : Forces 14 118 11 [1,7,9,0,5,0,3,0,0,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18689 : Forces 14 118 10 [1,7,9,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35268⟩, True.intro⟩, step35269⟩, True.intro⟩, step35270⟩, step35271⟩, step35272⟩, step35273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18690 : Forces 14 118 10 [1,7,0,9,5,0,3,0,0,0,0,4,2] [] Required := by
  refine priced 99 [(4,p 0xdb6daa520e4c831441882c518828c2),(1,p 0xdb6daa520e4c831439882c518828c2),(4,p 0xdb6caa520e4c831439882c518828c2),(1,p 0xdb6baa520e44731439882c518828c2),(1,p 0xdb6aa64a0e44731439882c518828c2),(2,p 0x2d6b264210)] ?_
  decide +kernel

theorem step18691 : Forces 14 118 10 [1,7,0,0,5,9,3,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(222,p 0xdb6dae5a0e29061282913c718838c2),(445,p 0xdb6daa520e250610828f2c518828c2),(555,p 0x6d7553210710830b1c318818c2),(334,p 0x36baa890838b1c318818c2)] ?_
  decide +kernel

theorem step35274 : Forces 14 118 11 [1,7,0,0,5,0,3,9,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step67089 : Forces 14 118 12 [1,7,10,0,5,0,3,9,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step67090 : Forces 14 118 12 [1,7,10,11,5,0,3,9,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step67091 : Forces 14 118 12 [1,7,10,0,5,11,3,9,0,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b6d7292814938949868a41852082902),(1,p 0xdb6a94940a49c58a41842082102),(1,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step150714 : Forces 14 118 14 [1,7,10,0,5,0,3,9,11,0,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step150715 : Forces 14 118 14 [1,7,10,13,5,0,3,9,11,0,0,4,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step150716 : Forces 14 118 14 [1,7,10,0,5,13,3,9,11,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step150717 : Forces 14 118 14 [1,7,10,0,5,0,3,9,11,13,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step150718 : Forces 14 118 14 [1,7,10,0,5,0,3,9,11,0,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step113675 : Forces 14 118 13 [1,7,10,0,5,0,3,9,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step150714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150715⟩, True.intro⟩, step150716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150717⟩, step150718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67092 : Forces 14 118 12 [1,7,10,0,5,0,3,9,11,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step113675
  decide +kernel

theorem step150719 : Forces 14 118 14 [1,7,10,0,5,0,3,9,0,11,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step150720 : Forces 14 118 14 [1,7,10,13,5,0,3,9,0,11,0,4,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step150721 : Forces 14 118 14 [1,7,10,0,5,13,3,9,0,11,0,4,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step168390 : Forces 14 118 15 [1,7,10,0,5,0,3,9,13,11,0,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step168391 : Forces 14 118 15 [1,7,10,14,5,0,3,9,13,11,0,4,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step168392 : Forces 14 118 15 [1,7,10,0,5,14,3,9,13,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step168393 : Forces 14 118 15 [1,7,10,0,5,0,3,9,13,11,14,4,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step150722 : Forces 14 118 14 [1,7,10,0,5,0,3,9,13,11,0,4,2] [] Required := by
  refine splitGap ?_ step168390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168391⟩, True.intro⟩, step168392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150723 : Forces 14 118 14 [1,7,10,0,5,0,3,9,0,11,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step113676 : Forces 14 118 13 [1,7,10,0,5,0,3,9,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step150719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150720⟩, True.intro⟩, step150721⟩, True.intro⟩, True.intro⟩, step150722⟩, True.intro⟩, step150723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67093 : Forces 14 118 12 [1,7,10,0,5,0,3,9,0,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step113676
  decide +kernel

theorem step67094 : Forces 14 118 12 [1,7,10,0,5,0,3,9,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35275 : Forces 14 118 11 [1,7,10,0,5,0,3,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step67089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67090⟩, True.intro⟩, step67091⟩, True.intro⟩, True.intro⟩, step67092⟩, step67093⟩, step67094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35276 : Forces 14 118 11 [1,7,0,10,5,0,3,9,0,0,0,4,2] [] Required := by
  refine priced 9997 [(357,p 0x6db6cb4a05a4e4c831441882c518828c2),(714,p 0x6db5ca4a0524e4c831439882c518828c2),(358,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step35277 : Forces 14 118 11 [1,7,0,0,5,10,3,9,0,0,0,4,2] [] Required := by
  refine priced 10000 [(189,p 0x36db65250292712930f2c518828c2),(377,p 0x36db25250292712930f2c518828c2),(189,p 0x36db25250292712930f2c418820c2),(94,p 0x1b6d5252812938b24418820c2),(189,p 0x1b655252812938b24418820c2),(377,p 0x1b655252812938b24318818c2),(94,p 0x1b5d5252812938b24318818c2)] ?_
  decide +kernel

theorem step35278 : Forces 14 118 11 [1,7,0,0,5,0,3,9,10,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6db354914a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step67095 : Forces 14 118 12 [1,7,0,0,5,0,3,9,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150724 : Forces 14 118 14 [1,7,11,0,5,0,3,9,0,10,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step150725 : Forces 14 118 14 [1,7,11,13,5,0,3,9,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step150726 : Forces 14 118 14 [1,7,11,0,5,13,3,9,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step150727 : Forces 14 118 14 [1,7,11,0,5,0,3,9,13,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step150728 : Forces 14 118 14 [1,7,11,0,5,0,3,9,0,10,13,4,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step113677 : Forces 14 118 13 [1,7,11,0,5,0,3,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step150724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150725⟩, True.intro⟩, step150726⟩, True.intro⟩, True.intro⟩, step150727⟩, True.intro⟩, step150728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67096 : Forces 14 118 12 [1,7,11,0,5,0,3,9,0,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step113677
  decide +kernel

theorem step67097 : Forces 14 118 12 [1,7,0,11,5,0,3,9,0,10,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a0524e44831439882c418820c2)] ?_
  decide +kernel

theorem step67098 : Forces 14 118 12 [1,7,0,0,5,11,3,9,0,10,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x1b356a2e5250292712930f2c418820c2),(527,p 0xd9ab515292814938d24418820c2),(526,p 0xd9ab515292812938b24418820c2)] ?_
  decide +kernel

theorem step67099 : Forces 14 118 12 [1,7,0,0,5,0,3,9,11,10,0,4,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step67100 : Forces 14 118 12 [1,7,0,0,5,0,3,9,0,10,11,4,2] [] Required := by
  refine priced 13 [(1,p 0xd94940a49c890628f2c518828c2),(1,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step35279 : Forces 14 118 11 [1,7,0,0,5,0,3,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step67095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67096⟩, step67097⟩, True.intro⟩, step67098⟩, True.intro⟩, True.intro⟩, step67099⟩, True.intro⟩, step67100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67101 : Forces 14 118 12 [1,7,0,0,5,0,3,9,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150729 : Forces 14 118 14 [1,7,11,0,5,0,3,9,0,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step150730 : Forces 14 118 14 [1,7,11,13,5,0,3,9,0,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step150731 : Forces 14 118 14 [1,7,11,0,5,13,3,9,0,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step177741 : Forces 14 118 16 [1,7,11,0,5,0,3,9,13,0,10,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step177742 : Forces 14 118 16 [1,7,11,15,5,0,3,9,13,0,10,4,2] [] Required := by
  refine priced 2 [(1,p 0xa528398c),(1,p 0x5294)] ?_
  decide +kernel

theorem step177743 : Forces 14 118 16 [1,7,11,0,5,15,3,9,13,0,10,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step177744 : Forces 14 118 16 [1,7,11,0,5,0,3,9,13,15,10,4,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step168394 : Forces 14 118 15 [1,7,11,0,5,0,3,9,13,0,10,4,2] [] Required := by
  refine splitGap ?_ step177741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177742⟩, True.intro⟩, step177743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150732 : Forces 14 118 14 [1,7,11,0,5,0,3,9,13,0,10,4,2] [] Required := by
  refine advance 10 12 ?_ step168394
  decide +kernel

theorem step150733 : Forces 14 118 14 [1,7,11,0,5,0,3,9,0,13,10,4,2] [] Required := by
  refine priced 10003 [(667,p 0x6ca4a0524e44831468a41852082902),(333,p 0x5494a04a4e44831458a41842082102),(667,p 0x1525281293911cc5162106)] ?_
  decide +kernel

theorem step113678 : Forces 14 118 13 [1,7,11,0,5,0,3,9,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step150729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150730⟩, True.intro⟩, step150731⟩, True.intro⟩, True.intro⟩, step150732⟩, step150733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67102 : Forces 14 118 12 [1,7,11,0,5,0,3,9,0,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step113678
  decide +kernel

theorem step67103 : Forces 14 118 12 [1,7,0,11,5,0,3,9,0,0,10,4,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step67104 : Forces 14 118 12 [1,7,0,0,5,11,3,9,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step150734 : Forces 14 118 14 [1,7,0,0,5,0,3,9,11,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step150735 : Forces 14 118 14 [1,7,13,0,5,0,3,9,11,0,10,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step150736 : Forces 14 118 14 [1,7,0,13,5,0,3,9,11,0,10,4,2] [] Required := by
  refine priced 9999 [(952,p 0xd9aa48a520528e4c831439882c518828c2),(477,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step150737 : Forces 14 118 14 [1,7,0,0,5,13,3,9,11,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step150738 : Forces 14 118 14 [1,7,0,0,5,0,3,9,11,13,10,4,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step113679 : Forces 14 118 13 [1,7,0,0,5,0,3,9,11,0,10,4,2] [] Required := by
  refine splitGap ?_ step150734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150735⟩, step150736⟩, True.intro⟩, step150737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67105 : Forces 14 118 12 [1,7,0,0,5,0,3,9,11,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step113679
  decide +kernel

theorem step67106 : Forces 14 118 12 [1,7,0,0,5,0,3,9,0,11,10,4,2] [] Required := by
  refine priced 13 [(1,p 0xd94940a49c890628f2c518828c2),(1,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step35280 : Forces 14 118 11 [1,7,0,0,5,0,3,9,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step67101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67102⟩, step67103⟩, True.intro⟩, step67104⟩, True.intro⟩, True.intro⟩, step67105⟩, step67106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18692 : Forces 14 118 10 [1,7,0,0,5,0,3,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35275⟩, step35276⟩, True.intro⟩, step35277⟩, True.intro⟩, True.intro⟩, step35278⟩, step35279⟩, step35280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18693 : Forces 14 118 10 [1,7,0,0,5,0,3,0,9,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f2c518828c2),(1,p 0xdae52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step35281 : Forces 14 118 11 [1,7,0,0,5,0,3,0,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step67107 : Forces 14 118 12 [1,7,10,0,5,0,3,0,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67108 : Forces 14 118 12 [1,7,10,11,5,0,3,0,0,9,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step67109 : Forces 14 118 12 [1,7,10,0,5,11,3,0,0,9,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x366ad46d5290712830941478c41852082902),(834,p 0x1ab59344841c2108)] ?_
  decide +kernel

theorem step113680 : Forces 14 118 13 [1,7,10,0,5,0,3,11,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step113681 : Forces 14 118 13 [1,7,10,12,5,0,3,11,0,9,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step113682 : Forces 14 118 13 [1,7,10,0,5,12,3,11,0,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step113683 : Forces 14 118 13 [1,7,10,0,5,0,3,11,12,9,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x6cd5a86ad24c931478a41852082902),(2,p 0x6cd5a86ad24c831478a41852082902),(1,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step113684 : Forces 14 118 13 [1,7,10,0,5,0,3,11,0,9,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step67110 : Forces 14 118 12 [1,7,10,0,5,0,3,11,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step113680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113681⟩, True.intro⟩, step113682⟩, True.intro⟩, True.intro⟩, step113683⟩, True.intro⟩, step113684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67111 : Forces 14 118 12 [1,7,10,0,5,0,3,0,11,9,0,4,2] [] Required := by
  refine priced 10001 [(909,p 0x366ad435692a520e4c831478a41852082902),(455,p 0x1b2d6a264a0e3c73142908)] ?_
  decide +kernel

theorem step67112 : Forces 14 118 12 [1,7,10,0,5,0,3,0,0,9,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35282 : Forces 14 118 11 [1,7,10,0,5,0,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step67107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67108⟩, True.intro⟩, step67109⟩, True.intro⟩, step67110⟩, step67111⟩, True.intro⟩, step67112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35283 : Forces 14 118 11 [1,7,0,10,5,0,3,0,0,9,0,4,2] [] Required := by
  refine priced 10003 [(351,p 0x6cd5a8dae520e4c8314418834518828c2),(175,p 0x6cd5a8dae520e4c8314398834518828c2),(176,p 0x6cd5a8daa520e4c831439882c518828c2),(351,p 0x6cd5a8baa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step35284 : Forces 14 118 11 [1,7,0,0,5,10,3,0,0,9,0,4,2] [] Required := by
  refine priced 10004 [(469,p 0x6cd5a8daa520e250610828f2c518828c2),(312,p 0x6cd5a8caa520e250610828f2c518828c2),(157,p 0x6cd5a8baa520e250610828f2c418820c2),(312,p 0x365ad4551210710830b1c318818c2),(313,p 0x192d6a2a89083891c318818c2)] ?_
  decide +kernel

theorem step67113 : Forces 14 118 12 [1,7,0,0,5,0,3,10,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113685 : Forces 14 118 13 [1,7,11,0,5,0,3,10,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step113686 : Forces 14 118 13 [1,7,11,12,5,0,3,10,0,9,0,4,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad45ca4a0524e4c83143988),(741,p 0x1b356a2e5250292722418a),(370,p 0x1b356a2a5250252722418a)] ?_
  decide +kernel

theorem step113687 : Forces 14 118 13 [1,7,11,0,5,12,3,10,0,9,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ab517292814938949878a41842082102),(513,p 0x6cd5a8a94940949c68841842082102),(256,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step113688 : Forces 14 118 13 [1,7,11,0,5,0,3,10,12,9,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x6cd5a86ad24c931478a41852082902),(2,p 0x6cd5a86ad24c831478a41852082902),(1,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step113689 : Forces 14 118 13 [1,7,11,0,5,0,3,10,0,9,12,4,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step67114 : Forces 14 118 12 [1,7,11,0,5,0,3,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step113685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113686⟩, True.intro⟩, step113687⟩, True.intro⟩, True.intro⟩, step113688⟩, True.intro⟩, step113689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67115 : Forces 14 118 12 [1,7,0,11,5,0,3,10,0,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e44831439882c518828c2),(1,p 0x366ad45ca4a0524e44831439882c418820c2)] ?_
  decide +kernel

theorem step67116 : Forces 14 118 12 [1,7,0,0,5,11,3,10,0,9,0,4,2] [] Required := by
  refine priced 10002 [(676,p 0x1b356a2e5250292712930f2c418820c2),(675,p 0xd9ab515292812938d24418820c2),(271,p 0xd96b515252812938b1c318818c2),(135,p 0xb5ac4a521c318818c2)] ?_
  decide +kernel

theorem step67117 : Forces 14 118 12 [1,7,0,0,5,0,3,10,11,9,0,4,2] [] Required := by
  refine priced 10000 [(500,p 0x366ad4356916b40b59ca92628f2c518828c2),(333,p 0x1b356a1ab48b5a0990628f2c518828c2),(167,p 0xd9ab50b5a4990628f2c518828c2),(1000,p 0x18c6)] ?_
  decide +kernel

theorem step67118 : Forces 14 118 12 [1,7,0,0,5,0,3,10,0,9,11,4,2] [] Required := by
  refine priced 13 [(1,p 0xd94940a49c890628f2c518828c2),(1,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step35285 : Forces 14 118 11 [1,7,0,0,5,0,3,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step67113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67114⟩, step67115⟩, True.intro⟩, step67116⟩, True.intro⟩, True.intro⟩, step67117⟩, True.intro⟩, step67118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35286 : Forces 14 118 11 [1,7,0,0,5,0,3,0,10,9,0,4,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c990628f2c518828c2),(370,p 0x6cd5a86ad254a41c990628d2c418820c2),(370,p 0x631818c6)] ?_
  decide +kernel

theorem step35287 : Forces 14 118 11 [1,7,0,0,5,0,3,0,0,9,10,4,2] [] Required := by
  refine priced 13 [(1,p 0x1b54a41c890628f2c518828c2),(1,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step18694 : Forces 14 118 10 [1,7,0,0,5,0,3,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step35281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35282⟩, step35283⟩, True.intro⟩, step35284⟩, True.intro⟩, step35285⟩, step35286⟩, True.intro⟩, step35287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35288 : Forces 14 118 11 [1,7,0,0,5,0,3,0,0,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step67119 : Forces 14 118 12 [1,7,10,0,5,0,3,0,0,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36dae520e4c831478c41852082902),(2,p 0x36aaa4a0e44731468841842082102),(2,p 0x2a9a6420e3c63142108)] ?_
  decide +kernel

theorem step67120 : Forces 14 118 12 [1,7,10,11,5,0,3,0,0,0,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db5ca41c99062873103186),(2,p 0x36aaa4a0e4473143188),(2,p 0x154d321071e318a)] ?_
  decide +kernel

theorem step67121 : Forces 14 118 12 [1,7,10,0,5,11,3,0,0,0,9,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1b5d3250710830841478c41852082902),(1612,p 0x1b4d32107162106),(1613,p 0x55344841c2108)] ?_
  decide +kernel

theorem step67122 : Forces 14 118 12 [1,7,10,0,5,0,3,11,0,0,9,4,2] [] Required := by
  refine priced 2 [(1,p 0xa9294873182108),(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step113690 : Forces 14 118 13 [1,7,10,0,5,0,3,0,11,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step113691 : Forces 14 118 13 [1,7,10,12,5,0,3,0,11,0,9,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step113692 : Forces 14 118 13 [1,7,10,0,5,12,3,0,11,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113693 : Forces 14 118 13 [1,7,10,0,5,0,3,12,11,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113694 : Forces 14 118 13 [1,7,10,0,5,0,3,0,11,12,9,4,2] [] Required := by
  refine priced 13 [(1,p 0x2a520e4c831478a41852082902),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step67123 : Forces 14 118 12 [1,7,10,0,5,0,3,0,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step113690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113691⟩, True.intro⟩, step113692⟩, True.intro⟩, step113693⟩, True.intro⟩, step113694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67124 : Forces 14 118 12 [1,7,10,0,5,0,3,0,0,11,9,4,2] [] Required := by
  refine priced 10000 [(385,p 0xdaa520e44831478a41852082902),(384,p 0xdaa520e44831458a41852082902),(769,p 0x2a990838f1cc5162106),(770,p 0x2689083873182108)] ?_
  decide +kernel

theorem step35289 : Forces 14 118 11 [1,7,10,0,5,0,3,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step67119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67120⟩, True.intro⟩, step67121⟩, True.intro⟩, step67122⟩, step67123⟩, step67124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35290 : Forces 14 118 11 [1,7,0,10,5,0,3,0,0,0,9,4,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step35291 : Forces 14 118 11 [1,7,0,0,5,10,3,0,0,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step35292 : Forces 14 118 11 [1,7,0,0,5,0,3,10,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step67125 : Forces 14 118 12 [1,7,0,0,5,0,3,0,10,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step113695 : Forces 14 118 13 [1,7,11,0,5,0,3,0,10,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step113696 : Forces 14 118 13 [1,7,11,12,5,0,3,0,10,0,9,4,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113697 : Forces 14 118 13 [1,7,11,0,5,12,3,0,10,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113698 : Forces 14 118 13 [1,7,11,0,5,0,3,12,10,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113699 : Forces 14 118 13 [1,7,11,0,5,0,3,0,10,12,9,4,2] [] Required := by
  refine priced 13 [(1,p 0x2a520e4c831478a41852082902),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step67126 : Forces 14 118 12 [1,7,11,0,5,0,3,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step113695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113696⟩, True.intro⟩, step113697⟩, True.intro⟩, step113698⟩, True.intro⟩, step113699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67127 : Forces 14 118 12 [1,7,0,11,5,0,3,0,10,0,9,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b35492a520e4c831439882c518828c2),(278,p 0x1b2d49264a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step67128 : Forces 14 118 12 [1,7,0,0,5,11,3,0,10,0,9,4,2] [] Required := by
  refine priced 9999 [(417,p 0x1b35492a520e250612828f2c518828c2),(416,p 0x1b35492a520e250610828f2c518828c2),(417,p 0x5ca524990838b1c318818c2),(417,p 0xa528890838b1c318818c2)] ?_
  decide +kernel

theorem step113700 : Forces 14 118 13 [1,7,0,0,5,0,3,11,10,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step183361 : Forces 14 118 17 [1,7,12,0,5,0,3,11,10,0,9,4,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step183362 : Forces 14 118 17 [1,7,12,16,5,0,3,11,10,0,9,4,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step183363 : Forces 14 118 17 [1,7,12,0,5,16,3,11,10,0,9,4,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step183364 : Forces 14 118 17 [1,7,12,0,5,0,3,11,10,16,9,4,2] [] Required := by
  refine priced 4 [(1,p 0xf1cc5162106)] ?_
  decide +kernel

theorem step177745 : Forces 14 118 16 [1,7,12,0,5,0,3,11,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step183361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183362⟩, True.intro⟩, step183363⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168395 : Forces 14 118 15 [1,7,12,0,5,0,3,11,10,0,9,4,2] [] Required := by
  refine advance 10 13 ?_ step177745
  decide +kernel

theorem step150739 : Forces 14 118 14 [1,7,12,0,5,0,3,11,10,0,9,4,2] [] Required := by
  refine advance 6 8 ?_ step168395
  decide +kernel

theorem step113701 : Forces 14 118 13 [1,7,12,0,5,0,3,11,10,0,9,4,2] [] Required := by
  refine advance 10 12 ?_ step150739
  decide +kernel

theorem step113702 : Forces 14 118 13 [1,7,0,12,5,0,3,11,10,0,9,4,2] [] Required := by
  refine priced 9999 [(952,p 0xd9aa48a520528e4c831439882c518828c2),(477,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step113703 : Forces 14 118 13 [1,7,0,0,5,12,3,11,10,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113704 : Forces 14 118 13 [1,7,0,0,5,0,3,11,10,12,9,4,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step67129 : Forces 14 118 12 [1,7,0,0,5,0,3,11,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step113700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113701⟩, step113702⟩, True.intro⟩, step113703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67130 : Forces 14 118 12 [1,7,0,0,5,0,3,0,10,11,9,4,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step35293 : Forces 14 118 11 [1,7,0,0,5,0,3,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step67125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67126⟩, step67127⟩, True.intro⟩, step67128⟩, True.intro⟩, step67129⟩, True.intro⟩, step67130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35294 : Forces 14 118 11 [1,7,0,0,5,0,3,0,0,10,9,4,2] [] Required := by
  refine priced 13 [(1,p 0x1b54a41c890628f2c518828c2),(1,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step18695 : Forces 14 118 10 [1,7,0,0,5,0,3,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step35288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35289⟩, step35290⟩, True.intro⟩, step35291⟩, True.intro⟩, step35292⟩, step35293⟩, step35294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9562 : Forces 14 118 9 [1,7,0,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18689⟩, step18690⟩, True.intro⟩, step18691⟩, True.intro⟩, step18692⟩, step18693⟩, step18694⟩, step18695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4029 : Forces 14 118 8 [1,7,0,0,5,0,3,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9562
  decide +kernel

end Pure14L118
