import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31791 : Forces 14 118 11 [1,3,0,0,6,0,8,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step58698 : Forces 14 118 12 [1,3,10,0,6,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step58699 : Forces 14 118 12 [1,3,10,11,6,0,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step58700 : Forces 14 118 12 [1,3,10,0,6,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100654 : Forces 14 118 13 [1,3,10,0,6,0,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step100655 : Forces 14 118 13 [1,3,10,12,6,0,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step100656 : Forces 14 118 13 [1,3,10,0,6,12,8,9,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step175971 : Forces 14 118 16 [1,3,10,0,6,0,8,9,11,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step175972 : Forces 14 118 16 [1,3,10,15,6,0,8,9,11,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step175973 : Forces 14 118 16 [1,3,10,0,6,15,8,9,11,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step175974 : Forces 14 118 16 [1,3,10,0,6,0,8,9,11,12,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165558 : Forces 14 118 15 [1,3,10,0,6,0,8,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step175971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175972⟩, True.intro⟩, step175973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141248 : Forces 14 118 14 [1,3,10,0,6,0,8,9,11,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165558
  decide +kernel

theorem step100657 : Forces 14 118 13 [1,3,10,0,6,0,8,9,11,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141248
  decide +kernel

theorem step100658 : Forces 14 118 13 [1,3,10,0,6,0,8,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58701 : Forces 14 118 12 [1,3,10,0,6,0,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100655⟩, True.intro⟩, step100656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100657⟩, step100658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100659 : Forces 14 118 13 [1,3,10,0,6,0,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step100660 : Forces 14 118 13 [1,3,10,12,6,0,8,9,0,11,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad46ca4a0524e4c83143988),(715,p 0x1b316a2a4a50252722398a)] ?_
  decide +kernel

theorem step175975 : Forces 14 118 16 [1,3,10,0,6,12,8,9,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175976 : Forces 14 118 16 [1,3,10,15,6,12,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step175977 : Forces 14 118 16 [1,3,10,0,6,12,8,9,15,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step175978 : Forces 14 118 16 [1,3,10,0,6,12,8,9,0,11,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step165559 : Forces 14 118 15 [1,3,10,0,6,12,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step175975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175977⟩, True.intro⟩, step175978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141249 : Forces 14 118 14 [1,3,10,0,6,12,8,9,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165559
  decide +kernel

theorem step100661 : Forces 14 118 13 [1,3,10,0,6,12,8,9,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141249
  decide +kernel

theorem step175979 : Forces 14 118 16 [1,3,10,0,6,0,8,9,12,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step175980 : Forces 14 118 16 [1,3,10,15,6,0,8,9,12,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step175981 : Forces 14 118 16 [1,3,10,0,6,15,8,9,12,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step182128 : Forces 14 118 17 [1,3,10,0,6,0,8,9,12,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step182129 : Forces 14 118 17 [1,3,10,16,6,0,8,9,12,11,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step182130 : Forces 14 118 17 [1,3,10,0,6,16,8,9,12,11,15,5,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step175982 : Forces 14 118 16 [1,3,10,0,6,0,8,9,12,11,15,5,2] [] Required := by
  refine splitGap ?_ step182128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182129⟩, True.intro⟩, step182130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165560 : Forces 14 118 15 [1,3,10,0,6,0,8,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step175979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175980⟩, True.intro⟩, step175981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141250 : Forces 14 118 14 [1,3,10,0,6,0,8,9,12,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165560
  decide +kernel

theorem step100662 : Forces 14 118 13 [1,3,10,0,6,0,8,9,12,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141250
  decide +kernel

theorem step100663 : Forces 14 118 13 [1,3,10,0,6,0,8,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58702 : Forces 14 118 12 [1,3,10,0,6,0,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100660⟩, True.intro⟩, step100661⟩, True.intro⟩, True.intro⟩, step100662⟩, True.intro⟩, step100663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58703 : Forces 14 118 12 [1,3,10,0,6,0,8,9,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step31792 : Forces 14 118 11 [1,3,10,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58699⟩, True.intro⟩, step58700⟩, True.intro⟩, True.intro⟩, step58701⟩, step58702⟩, step58703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58704 : Forces 14 118 12 [1,3,0,10,6,0,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step58705 : Forces 14 118 12 [1,3,11,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step58706 : Forces 14 118 12 [1,3,0,10,6,11,8,9,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100664 : Forces 14 118 13 [1,3,0,10,6,0,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100665 : Forces 14 118 13 [1,3,12,10,6,0,8,9,11,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step100666 : Forces 14 118 13 [1,3,0,10,6,12,8,9,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step100667 : Forces 14 118 13 [1,3,0,10,6,0,8,9,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step100668 : Forces 14 118 13 [1,3,0,10,6,0,8,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58707 : Forces 14 118 12 [1,3,0,10,6,0,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100665⟩, True.intro⟩, True.intro⟩, step100666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100667⟩, step100668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100669 : Forces 14 118 13 [1,3,0,10,6,0,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100670 : Forces 14 118 13 [1,3,12,10,6,0,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step141251 : Forces 14 118 14 [1,3,0,10,6,12,8,9,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141252 : Forces 14 118 14 [1,3,13,10,6,12,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step141253 : Forces 14 118 14 [1,3,0,10,6,12,8,9,13,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step141254 : Forces 14 118 14 [1,3,0,10,6,12,8,9,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100671 : Forces 14 118 13 [1,3,0,10,6,12,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step141251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141253⟩, True.intro⟩, step141254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100672 : Forces 14 118 13 [1,3,0,10,6,0,8,9,12,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step100673 : Forces 14 118 13 [1,3,0,10,6,0,8,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58708 : Forces 14 118 12 [1,3,0,10,6,0,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100670⟩, True.intro⟩, True.intro⟩, step100671⟩, True.intro⟩, True.intro⟩, step100672⟩, True.intro⟩, step100673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58709 : Forces 14 118 12 [1,3,0,10,6,0,8,9,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31793 : Forces 14 118 11 [1,3,0,10,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58705⟩, True.intro⟩, True.intro⟩, step58706⟩, True.intro⟩, True.intro⟩, step58707⟩, step58708⟩, step58709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58710 : Forces 14 118 12 [1,3,0,0,6,10,8,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step58711 : Forces 14 118 12 [1,3,11,0,6,10,8,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step58712 : Forces 14 118 12 [1,3,0,11,6,10,8,9,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step100674 : Forces 14 118 13 [1,3,0,0,6,10,8,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step100675 : Forces 14 118 13 [1,3,12,0,6,10,8,9,11,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step100676 : Forces 14 118 13 [1,3,0,12,6,10,8,9,11,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step141255 : Forces 14 118 14 [1,3,0,0,6,10,8,9,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141256 : Forces 14 118 14 [1,3,13,0,6,10,8,9,11,12,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step141257 : Forces 14 118 14 [1,3,0,13,6,10,8,9,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step141258 : Forces 14 118 14 [1,3,0,0,6,10,8,9,11,12,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100677 : Forces 14 118 13 [1,3,0,0,6,10,8,9,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step141255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141256⟩, step141257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100678 : Forces 14 118 13 [1,3,0,0,6,10,8,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58713 : Forces 14 118 12 [1,3,0,0,6,10,8,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100675⟩, step100676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100677⟩, step100678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100679 : Forces 14 118 13 [1,3,0,0,6,10,8,9,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step100680 : Forces 14 118 13 [1,3,12,0,6,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step100681 : Forces 14 118 13 [1,3,0,12,6,10,8,9,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step141259 : Forces 14 118 14 [1,3,0,0,6,10,8,9,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141260 : Forces 14 118 14 [1,3,13,0,6,10,8,9,12,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step141261 : Forces 14 118 14 [1,3,0,13,6,10,8,9,12,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step141262 : Forces 14 118 14 [1,3,0,0,6,10,8,9,12,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step100682 : Forces 14 118 13 [1,3,0,0,6,10,8,9,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step141259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141260⟩, step141261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100683 : Forces 14 118 13 [1,3,0,0,6,10,8,9,0,11,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58714 : Forces 14 118 12 [1,3,0,0,6,10,8,9,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100680⟩, step100681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100682⟩, True.intro⟩, step100683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58715 : Forces 14 118 12 [1,3,0,0,6,10,8,9,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step31794 : Forces 14 118 11 [1,3,0,0,6,10,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58711⟩, step58712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58713⟩, step58714⟩, step58715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58716 : Forces 14 118 12 [1,3,0,0,6,0,8,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step100684 : Forces 14 118 13 [1,3,11,0,6,0,8,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step100685 : Forces 14 118 13 [1,3,11,12,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step141263 : Forces 14 118 14 [1,3,11,0,6,12,8,9,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step141264 : Forces 14 118 14 [1,3,11,13,6,12,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step182131 : Forces 14 118 17 [1,3,11,0,6,12,8,9,10,13,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182132 : Forces 14 118 17 [1,3,11,16,6,12,8,9,10,13,0,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step182133 : Forces 14 118 17 [1,3,11,0,6,12,8,9,10,13,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step175983 : Forces 14 118 16 [1,3,11,0,6,12,8,9,10,13,0,5,2] [] Required := by
  refine splitGap ?_ step182131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182132⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165561 : Forces 14 118 15 [1,3,11,0,6,12,8,9,10,13,0,5,2] [] Required := by
  refine advance 0 3 ?_ step175983
  decide +kernel

theorem step141265 : Forces 14 118 14 [1,3,11,0,6,12,8,9,10,13,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165561
  decide +kernel

theorem step141266 : Forces 14 118 14 [1,3,11,0,6,12,8,9,10,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100686 : Forces 14 118 13 [1,3,11,0,6,12,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step141263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141265⟩, step141266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141267 : Forces 14 118 14 [1,3,11,0,6,0,8,9,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141268 : Forces 14 118 14 [1,3,11,13,6,0,8,9,10,12,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141269 : Forces 14 118 14 [1,3,11,0,6,13,8,9,10,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step182134 : Forces 14 118 17 [1,3,11,0,6,0,8,9,10,12,13,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step182135 : Forces 14 118 17 [1,3,11,16,6,0,8,9,10,12,13,5,2] [] Required := by
  refine collision 1 4 9 12 30 ?_
  decide +kernel

theorem step182136 : Forces 14 118 17 [1,3,11,0,6,16,8,9,10,12,13,5,2] [] Required := by
  refine collision 4 7 9 12 30 ?_
  decide +kernel

theorem step175984 : Forces 14 118 16 [1,3,11,0,6,0,8,9,10,12,13,5,2] [] Required := by
  refine splitGap ?_ step182134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182135⟩, True.intro⟩, step182136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165562 : Forces 14 118 15 [1,3,11,0,6,0,8,9,10,12,13,5,2] [] Required := by
  refine advance 0 3 ?_ step175984
  decide +kernel

theorem step141270 : Forces 14 118 14 [1,3,11,0,6,0,8,9,10,12,13,5,2] [] Required := by
  refine advance 1 3 ?_ step165562
  decide +kernel

theorem step100687 : Forces 14 118 13 [1,3,11,0,6,0,8,9,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step141267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141268⟩, True.intro⟩, step141269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100688 : Forces 14 118 13 [1,3,11,0,6,0,8,9,10,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58717 : Forces 14 118 12 [1,3,11,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100685⟩, True.intro⟩, step100686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100687⟩, step100688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58718 : Forces 14 118 12 [1,3,0,11,6,0,8,9,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step58719 : Forces 14 118 12 [1,3,0,0,6,11,8,9,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step100689 : Forces 14 118 13 [1,3,0,0,6,0,8,9,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141271 : Forces 14 118 14 [1,3,12,0,6,0,8,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141272 : Forces 14 118 14 [1,3,12,13,6,0,8,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141273 : Forces 14 118 14 [1,3,12,0,6,13,8,9,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141274 : Forces 14 118 14 [1,3,12,0,6,0,8,9,10,11,13,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x4c831468a41852082902),(526,p 0x3c63142108)] ?_
  decide +kernel

theorem step100690 : Forces 14 118 13 [1,3,12,0,6,0,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step141271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141272⟩, True.intro⟩, step141273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100691 : Forces 14 118 13 [1,3,0,12,6,0,8,9,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step141275 : Forces 14 118 14 [1,3,0,0,6,12,8,9,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141276 : Forces 14 118 14 [1,3,13,0,6,12,8,9,10,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step141277 : Forces 14 118 14 [1,3,0,13,6,12,8,9,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141278 : Forces 14 118 14 [1,3,0,0,6,12,8,9,10,11,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100692 : Forces 14 118 13 [1,3,0,0,6,12,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step141275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141276⟩, step141277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100693 : Forces 14 118 13 [1,3,0,0,6,0,8,9,10,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58720 : Forces 14 118 12 [1,3,0,0,6,0,8,9,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step100689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100690⟩, step100691⟩, True.intro⟩, step100692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100694 : Forces 14 118 13 [1,3,0,0,6,0,8,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step100695 : Forces 14 118 13 [1,3,12,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100696 : Forces 14 118 13 [1,3,0,12,6,0,8,9,10,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100697 : Forces 14 118 13 [1,3,0,0,6,12,8,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step100698 : Forces 14 118 13 [1,3,0,0,6,0,8,9,10,12,11,5,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step58721 : Forces 14 118 12 [1,3,0,0,6,0,8,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step100694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100695⟩, step100696⟩, True.intro⟩, step100697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31795 : Forces 14 118 11 [1,3,0,0,6,0,8,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58717⟩, step58718⟩, True.intro⟩, step58719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58720⟩, step58721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58722 : Forces 14 118 12 [1,3,0,0,6,0,8,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step100699 : Forces 14 118 13 [1,3,11,0,6,0,8,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step100700 : Forces 14 118 13 [1,3,11,12,6,0,8,9,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step141279 : Forces 14 118 14 [1,3,11,0,6,12,8,9,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141280 : Forces 14 118 14 [1,3,11,13,6,12,8,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step182137 : Forces 14 118 17 [1,3,11,0,6,12,8,9,13,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182138 : Forces 14 118 17 [1,3,11,16,6,12,8,9,13,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step182139 : Forces 14 118 17 [1,3,11,0,6,12,8,9,13,10,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step175985 : Forces 14 118 16 [1,3,11,0,6,12,8,9,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step182137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165563 : Forces 14 118 15 [1,3,11,0,6,12,8,9,13,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step175985
  decide +kernel

theorem step141281 : Forces 14 118 14 [1,3,11,0,6,12,8,9,13,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step165563
  decide +kernel

theorem step141282 : Forces 14 118 14 [1,3,11,0,6,12,8,9,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100701 : Forces 14 118 13 [1,3,11,0,6,12,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141281⟩, True.intro⟩, step141282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141283 : Forces 14 118 14 [1,3,11,0,6,0,8,9,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141284 : Forces 14 118 14 [1,3,11,13,6,0,8,9,12,10,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a85ad24483143188),(527,p 0x366ad44483143188),(526,p 0x1b356a22398a)] ?_
  decide +kernel

theorem step141285 : Forces 14 118 14 [1,3,11,0,6,13,8,9,12,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step182140 : Forces 14 118 17 [1,3,11,0,6,0,8,9,12,10,13,5,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step182141 : Forces 14 118 17 [1,3,11,16,6,0,8,9,12,10,13,5,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step182142 : Forces 14 118 17 [1,3,11,0,6,16,8,9,12,10,13,5,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step175986 : Forces 14 118 16 [1,3,11,0,6,0,8,9,12,10,13,5,2] [] Required := by
  refine splitGap ?_ step182140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182141⟩, True.intro⟩, step182142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165564 : Forces 14 118 15 [1,3,11,0,6,0,8,9,12,10,13,5,2] [] Required := by
  refine advance 0 3 ?_ step175986
  decide +kernel

theorem step141286 : Forces 14 118 14 [1,3,11,0,6,0,8,9,12,10,13,5,2] [] Required := by
  refine advance 1 3 ?_ step165564
  decide +kernel

theorem step100702 : Forces 14 118 13 [1,3,11,0,6,0,8,9,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step141283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141284⟩, True.intro⟩, step141285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100703 : Forces 14 118 13 [1,3,11,0,6,0,8,9,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58723 : Forces 14 118 12 [1,3,11,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100700⟩, True.intro⟩, step100701⟩, True.intro⟩, True.intro⟩, step100702⟩, True.intro⟩, step100703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58724 : Forces 14 118 12 [1,3,0,11,6,0,8,9,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step58725 : Forces 14 118 12 [1,3,0,0,6,11,8,9,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step100704 : Forces 14 118 13 [1,3,0,0,6,0,8,9,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141287 : Forces 14 118 14 [1,3,12,0,6,0,8,9,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141288 : Forces 14 118 14 [1,3,12,13,6,0,8,9,11,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step141289 : Forces 14 118 14 [1,3,12,0,6,13,8,9,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141290 : Forces 14 118 14 [1,3,12,0,6,0,8,9,11,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100705 : Forces 14 118 13 [1,3,12,0,6,0,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step141287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141288⟩, True.intro⟩, step141289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100706 : Forces 14 118 13 [1,3,0,12,6,0,8,9,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step100707 : Forces 14 118 13 [1,3,0,0,6,12,8,9,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step100708 : Forces 14 118 13 [1,3,0,0,6,0,8,9,11,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step58726 : Forces 14 118 12 [1,3,0,0,6,0,8,9,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step100704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100705⟩, step100706⟩, True.intro⟩, step100707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100709 : Forces 14 118 13 [1,3,0,0,6,0,8,9,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step100710 : Forces 14 118 13 [1,3,12,0,6,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100711 : Forces 14 118 13 [1,3,0,12,6,0,8,9,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100712 : Forces 14 118 13 [1,3,0,0,6,12,8,9,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step100713 : Forces 14 118 13 [1,3,0,0,6,0,8,9,12,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step58727 : Forces 14 118 12 [1,3,0,0,6,0,8,9,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step100709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100710⟩, step100711⟩, True.intro⟩, step100712⟩, True.intro⟩, True.intro⟩, step100713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31796 : Forces 14 118 11 [1,3,0,0,6,0,8,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58723⟩, step58724⟩, True.intro⟩, step58725⟩, True.intro⟩, True.intro⟩, step58726⟩, True.intro⟩, step58727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31797 : Forces 14 118 11 [1,3,0,0,6,0,8,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17332 : Forces 14 118 10 [1,3,0,0,6,0,8,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31792⟩, step31793⟩, True.intro⟩, step31794⟩, True.intro⟩, True.intro⟩, step31795⟩, step31796⟩, step31797⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
