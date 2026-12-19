import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31868 : Forces 14 118 11 [1,3,9,0,6,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step31869 : Forces 14 118 11 [1,3,9,10,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step31870 : Forces 14 118 11 [1,3,9,0,6,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x32529444739c2108),(1428,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step58992 : Forces 14 118 12 [1,3,9,0,6,0,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step58993 : Forces 14 118 12 [1,3,9,11,6,0,10,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step58994 : Forces 14 118 12 [1,3,9,0,6,11,10,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step165624 : Forces 14 118 15 [1,3,9,0,6,0,10,11,8,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step165625 : Forces 14 118 15 [1,3,9,14,6,0,10,11,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step176096 : Forces 14 118 16 [1,3,9,0,6,14,10,11,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176097 : Forces 14 118 16 [1,3,9,15,6,14,10,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step182202 : Forces 14 118 17 [1,3,9,0,6,14,10,11,8,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182203 : Forces 14 118 17 [1,3,9,16,6,14,10,11,8,15,0,5,2] [] Required := by
  refine collision 1 5 7 10 34 ?_
  decide +kernel

theorem step182204 : Forces 14 118 17 [1,3,9,0,6,14,10,11,8,15,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176098 : Forces 14 118 16 [1,3,9,0,6,14,10,11,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step182202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176099 : Forces 14 118 16 [1,3,9,0,6,14,10,11,8,0,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step165626 : Forces 14 118 15 [1,3,9,0,6,14,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step176096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176098⟩, step176099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176100 : Forces 14 118 16 [1,3,9,0,6,0,10,11,8,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176101 : Forces 14 118 16 [1,3,9,15,6,0,10,11,8,14,0,5,2] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step176102 : Forces 14 118 16 [1,3,9,0,6,15,10,11,8,14,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176103 : Forces 14 118 16 [1,3,9,0,6,0,10,11,8,14,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step165627 : Forces 14 118 15 [1,3,9,0,6,0,10,11,8,14,0,5,2] [] Required := by
  refine splitGap ?_ step176100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176101⟩, True.intro⟩, step176102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165628 : Forces 14 118 15 [1,3,9,0,6,0,10,11,8,0,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step141667 : Forces 14 118 14 [1,3,9,0,6,0,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step165624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165625⟩, True.intro⟩, step165626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165627⟩, step165628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101202 : Forces 14 118 13 [1,3,9,0,6,0,10,11,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step141667
  decide +kernel

theorem step58995 : Forces 14 118 12 [1,3,9,0,6,0,10,11,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step101202
  decide +kernel

theorem step58996 : Forces 14 118 12 [1,3,9,0,6,0,10,0,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step58997 : Forces 14 118 12 [1,3,9,0,6,0,10,0,8,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step31871 : Forces 14 118 11 [1,3,9,0,6,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58993⟩, True.intro⟩, step58994⟩, True.intro⟩, step58995⟩, True.intro⟩, step58996⟩, step58997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58998 : Forces 14 118 12 [1,3,9,0,6,0,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step58999 : Forces 14 118 12 [1,3,9,11,6,0,0,10,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step59000 : Forces 14 118 12 [1,3,9,0,6,11,0,10,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step165629 : Forces 14 118 15 [1,3,9,0,6,0,11,10,8,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step165630 : Forces 14 118 15 [1,3,9,14,6,0,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step176104 : Forces 14 118 16 [1,3,9,0,6,14,11,10,8,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176105 : Forces 14 118 16 [1,3,9,15,6,14,11,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step182205 : Forces 14 118 17 [1,3,9,0,6,14,11,10,8,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182206 : Forces 14 118 17 [1,3,9,16,6,14,11,10,8,15,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182207 : Forces 14 118 17 [1,3,9,0,6,14,11,10,8,15,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176106 : Forces 14 118 16 [1,3,9,0,6,14,11,10,8,15,0,5,2] [] Required := by
  refine splitGap ?_ step182205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176107 : Forces 14 118 16 [1,3,9,0,6,14,11,10,8,0,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step165631 : Forces 14 118 15 [1,3,9,0,6,14,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step176104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176106⟩, step176107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176108 : Forces 14 118 16 [1,3,9,0,6,0,11,10,8,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176109 : Forces 14 118 16 [1,3,9,15,6,0,11,10,8,14,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step176110 : Forces 14 118 16 [1,3,9,0,6,15,11,10,8,14,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step176111 : Forces 14 118 16 [1,3,9,0,6,0,11,10,8,14,15,5,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step165632 : Forces 14 118 15 [1,3,9,0,6,0,11,10,8,14,0,5,2] [] Required := by
  refine splitGap ?_ step176108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176109⟩, True.intro⟩, step176110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165633 : Forces 14 118 15 [1,3,9,0,6,0,11,10,8,0,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step141668 : Forces 14 118 14 [1,3,9,0,6,0,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step165629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165630⟩, True.intro⟩, step165631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165632⟩, step165633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101203 : Forces 14 118 13 [1,3,9,0,6,0,11,10,8,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step141668
  decide +kernel

theorem step59001 : Forces 14 118 12 [1,3,9,0,6,0,11,10,8,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step101203
  decide +kernel

theorem step59002 : Forces 14 118 12 [1,3,9,0,6,0,0,10,8,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a18b49344731468a41852082902),(1,p 0x2d6b1e318c),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step59003 : Forces 14 118 12 [1,3,9,0,6,0,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31872 : Forces 14 118 11 [1,3,9,0,6,0,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step58998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58999⟩, True.intro⟩, step59000⟩, step59001⟩, True.intro⟩, True.intro⟩, step59002⟩, step59003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31873 : Forces 14 118 11 [1,3,9,0,6,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255344731468a41852082902),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step31874 : Forces 14 118 11 [1,3,9,0,6,0,0,0,8,0,10,5,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(2500,p 0x14a5133c63182108),(2500,p 0x1e318c)] ?_
  decide +kernel

theorem step17345 : Forces 14 118 10 [1,3,9,0,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31869⟩, True.intro⟩, step31870⟩, step31871⟩, step31872⟩, True.intro⟩, step31873⟩, step31874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31875 : Forces 14 118 11 [1,3,0,9,6,0,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step31876 : Forces 14 118 11 [1,3,10,9,6,0,0,0,8,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step31877 : Forces 14 118 11 [1,3,0,9,6,10,0,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(227,p 0x6db354936a92730939441c834618830c2),(228,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492a992730839439c834518828c2),(455,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step59004 : Forces 14 118 12 [1,3,0,9,6,0,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step59005 : Forces 14 118 12 [1,3,11,9,6,0,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step59006 : Forces 14 118 12 [1,3,0,9,6,11,10,0,8,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907128309414420834618830c2),(1,p 0x36d9aa4972907128309414420834518828c2),(2,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step101204 : Forces 14 118 13 [1,3,0,9,6,0,10,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step101205 : Forces 14 118 13 [1,3,12,9,6,0,10,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step101206 : Forces 14 118 13 [1,3,0,9,6,12,10,11,8,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step101207 : Forces 14 118 13 [1,3,0,9,6,0,10,11,8,12,0,5,2] [] Required := by
  refine priced 10001 [(108,p 0xd9ab50d5a46ad0549314418834618830c2),(645,p 0xd9ab50d5a45ad04c831439882c518828c2),(322,p 0x6cd5a85ad244831439882c518828c2)] ?_
  decide +kernel

theorem step101208 : Forces 14 118 13 [1,3,0,9,6,0,10,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59007 : Forces 14 118 12 [1,3,0,9,6,0,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101205⟩, True.intro⟩, True.intro⟩, step101206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101207⟩, step101208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59008 : Forces 14 118 12 [1,3,0,9,6,0,10,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step101209 : Forces 14 118 13 [1,3,0,9,6,0,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101210 : Forces 14 118 13 [1,3,12,9,6,0,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101211 : Forces 14 118 13 [1,3,0,9,6,12,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step141669 : Forces 14 118 14 [1,3,0,9,6,0,10,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141670 : Forces 14 118 14 [1,3,13,9,6,0,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step165634 : Forces 14 118 15 [1,3,0,9,6,13,10,12,8,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step165635 : Forces 14 118 15 [1,3,14,9,6,13,10,12,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step165636 : Forces 14 118 15 [1,3,0,9,6,13,10,12,8,14,11,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step141671 : Forces 14 118 14 [1,3,0,9,6,13,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step165634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141672 : Forces 14 118 14 [1,3,0,9,6,0,10,12,8,13,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step101212 : Forces 14 118 13 [1,3,0,9,6,0,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step141669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141670⟩, True.intro⟩, True.intro⟩, step141671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101213 : Forces 14 118 13 [1,3,0,9,6,0,10,0,8,12,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step59009 : Forces 14 118 12 [1,3,0,9,6,0,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step101209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101210⟩, True.intro⟩, True.intro⟩, step101211⟩, True.intro⟩, step101212⟩, True.intro⟩, step101213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31878 : Forces 14 118 11 [1,3,0,9,6,0,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59005⟩, True.intro⟩, True.intro⟩, step59006⟩, True.intro⟩, step59007⟩, True.intro⟩, step59008⟩, step59009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59010 : Forces 14 118 12 [1,3,0,9,6,0,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step59011 : Forces 14 118 12 [1,3,11,9,6,0,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step59012 : Forces 14 118 12 [1,3,0,9,6,11,0,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step101214 : Forces 14 118 13 [1,3,0,9,6,0,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step101215 : Forces 14 118 13 [1,3,12,9,6,0,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step101216 : Forces 14 118 13 [1,3,0,9,6,12,11,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step101217 : Forces 14 118 13 [1,3,0,9,6,0,11,10,8,12,0,5,2] [] Required := by
  refine priced 10001 [(108,p 0xd9ab50d5a46ad0549314418834618830c2),(645,p 0xd9ab50d5a45ad04c831439882c518828c2),(322,p 0x6cd5a85ad244831439882c518828c2)] ?_
  decide +kernel

theorem step141673 : Forces 14 118 14 [1,3,0,9,6,0,11,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step141674 : Forces 14 118 14 [1,3,13,9,6,0,11,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141675 : Forces 14 118 14 [1,3,0,9,6,13,11,10,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step141676 : Forces 14 118 14 [1,3,0,9,6,0,11,10,8,13,12,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step101218 : Forces 14 118 13 [1,3,0,9,6,0,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step141673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141674⟩, True.intro⟩, True.intro⟩, step141675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59013 : Forces 14 118 12 [1,3,0,9,6,0,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101215⟩, True.intro⟩, True.intro⟩, step101216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101217⟩, step101218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59014 : Forces 14 118 12 [1,3,0,9,6,0,0,10,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step59015 : Forces 14 118 12 [1,3,0,9,6,0,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31879 : Forces 14 118 11 [1,3,0,9,6,0,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59011⟩, True.intro⟩, True.intro⟩, step59012⟩, step59013⟩, True.intro⟩, True.intro⟩, step59014⟩, step59015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31880 : Forces 14 118 11 [1,3,0,9,6,0,0,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step31881 : Forces 14 118 11 [1,3,0,9,6,0,0,0,8,0,10,5,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step17346 : Forces 14 118 10 [1,3,0,9,6,0,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31876⟩, True.intro⟩, True.intro⟩, step31877⟩, step31878⟩, step31879⟩, True.intro⟩, step31880⟩, step31881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31882 : Forces 14 118 11 [1,3,0,0,6,9,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step31883 : Forces 14 118 11 [1,3,10,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x6db35492ea92730939478c41862083102),(715,p 0x32529444739c2108),(1428,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step31884 : Forces 14 118 11 [1,3,0,10,6,9,0,0,8,0,0,5,2] [] Required := by
  refine priced 21 [(1,p 0x6db354932a92730939441c834618830c2),(1,p 0x6db35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step59016 : Forces 14 118 12 [1,3,0,0,6,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step59017 : Forces 14 118 12 [1,3,11,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step101219 : Forces 14 118 13 [1,3,0,11,6,9,10,0,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step101220 : Forces 14 118 13 [1,3,12,11,6,9,10,0,8,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step101221 : Forces 14 118 13 [1,3,0,11,6,9,10,12,8,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step101222 : Forces 14 118 13 [1,3,0,11,6,9,10,0,8,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step101223 : Forces 14 118 13 [1,3,0,11,6,9,10,0,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step59018 : Forces 14 118 12 [1,3,0,11,6,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101221⟩, True.intro⟩, step101222⟩, step101223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59019 : Forces 14 118 12 [1,3,0,0,6,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step59020 : Forces 14 118 12 [1,3,0,0,6,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step101224 : Forces 14 118 13 [1,3,0,0,6,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step101225 : Forces 14 118 13 [1,3,12,0,6,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101226 : Forces 14 118 13 [1,3,0,12,6,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step141677 : Forces 14 118 14 [1,3,0,0,6,9,10,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141678 : Forces 14 118 14 [1,3,13,0,6,9,10,12,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141679 : Forces 14 118 14 [1,3,0,13,6,9,10,12,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step141680 : Forces 14 118 14 [1,3,0,0,6,9,10,12,8,13,11,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step101227 : Forces 14 118 13 [1,3,0,0,6,9,10,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step141677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141678⟩, step141679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141681 : Forces 14 118 14 [1,3,0,0,6,9,10,0,8,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step141682 : Forces 14 118 14 [1,3,13,0,6,9,10,0,8,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141683 : Forces 14 118 14 [1,3,0,13,6,9,10,0,8,12,11,5,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step141684 : Forces 14 118 14 [1,3,0,0,6,9,10,13,8,12,11,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step101228 : Forces 14 118 13 [1,3,0,0,6,9,10,0,8,12,11,5,2] [] Required := by
  refine splitGap ?_ step141681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141682⟩, step141683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59021 : Forces 14 118 12 [1,3,0,0,6,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step101224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101225⟩, step101226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101227⟩, True.intro⟩, step101228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31885 : Forces 14 118 11 [1,3,0,0,6,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59017⟩, step59018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59019⟩, True.intro⟩, step59020⟩, step59021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59022 : Forces 14 118 12 [1,3,0,0,6,9,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step59023 : Forces 14 118 12 [1,3,11,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59024 : Forces 14 118 12 [1,3,0,11,6,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step101229 : Forces 14 118 13 [1,3,0,0,6,9,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step101230 : Forces 14 118 13 [1,3,12,0,6,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step101231 : Forces 14 118 13 [1,3,0,12,6,9,11,10,8,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step101232 : Forces 14 118 13 [1,3,0,0,6,9,11,10,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step141685 : Forces 14 118 14 [1,3,0,0,6,9,11,10,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step141686 : Forces 14 118 14 [1,3,13,0,6,9,11,10,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141687 : Forces 14 118 14 [1,3,0,13,6,9,11,10,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141688 : Forces 14 118 14 [1,3,0,0,6,9,11,10,8,13,12,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step101233 : Forces 14 118 13 [1,3,0,0,6,9,11,10,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step141685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141686⟩, step141687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59025 : Forces 14 118 12 [1,3,0,0,6,9,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step101229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101230⟩, step101231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101232⟩, step101233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101234 : Forces 14 118 13 [1,3,0,0,6,9,0,10,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101235 : Forces 14 118 13 [1,3,12,0,6,9,0,10,8,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step101236 : Forces 14 118 13 [1,3,0,12,6,9,0,10,8,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step141689 : Forces 14 118 14 [1,3,0,0,6,9,12,10,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step165637 : Forces 14 118 15 [1,3,13,0,6,9,12,10,8,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165638 : Forces 14 118 15 [1,3,13,14,6,9,12,10,8,11,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step165639 : Forces 14 118 15 [1,3,13,0,6,9,12,10,8,11,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step141690 : Forces 14 118 14 [1,3,13,0,6,9,12,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step165637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141691 : Forces 14 118 14 [1,3,0,13,6,9,12,10,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step141692 : Forces 14 118 14 [1,3,0,0,6,9,12,10,8,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step101237 : Forces 14 118 13 [1,3,0,0,6,9,12,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step141689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141690⟩, step141691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101238 : Forces 14 118 13 [1,3,0,0,6,9,0,10,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59026 : Forces 14 118 12 [1,3,0,0,6,9,0,10,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step101234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101235⟩, step101236⟩, True.intro⟩, True.intro⟩, step101237⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59027 : Forces 14 118 12 [1,3,0,0,6,9,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31886 : Forces 14 118 11 [1,3,0,0,6,9,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step59022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59023⟩, step59024⟩, True.intro⟩, True.intro⟩, step59025⟩, True.intro⟩, True.intro⟩, step59026⟩, step59027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59028 : Forces 14 118 12 [1,3,0,0,6,9,0,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step59029 : Forces 14 118 12 [1,3,11,0,6,9,0,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59030 : Forces 14 118 12 [1,3,0,11,6,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step101239 : Forces 14 118 13 [1,3,0,0,6,9,11,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step101240 : Forces 14 118 13 [1,3,12,0,6,9,11,0,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step101241 : Forces 14 118 13 [1,3,0,12,6,9,11,0,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101242 : Forces 14 118 13 [1,3,0,0,6,9,11,12,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step141693 : Forces 14 118 14 [1,3,0,0,6,9,11,0,8,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step141694 : Forces 14 118 14 [1,3,13,0,6,9,11,0,8,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141695 : Forces 14 118 14 [1,3,0,13,6,9,11,0,8,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141696 : Forces 14 118 14 [1,3,0,0,6,9,11,13,8,10,12,5,2] [] Required := by
  refine priced 13 [(1,p 0xf34518828c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step101243 : Forces 14 118 13 [1,3,0,0,6,9,11,0,8,10,12,5,2] [] Required := by
  refine splitGap ?_ step141693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141694⟩, step141695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59031 : Forces 14 118 12 [1,3,0,0,6,9,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step101239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101240⟩, step101241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101242⟩, True.intro⟩, True.intro⟩, step101243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101244 : Forces 14 118 13 [1,3,0,0,6,9,0,11,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101245 : Forces 14 118 13 [1,3,12,0,6,9,0,11,8,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step101246 : Forces 14 118 13 [1,3,0,12,6,9,0,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step141697 : Forces 14 118 14 [1,3,0,0,6,9,12,11,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step165640 : Forces 14 118 15 [1,3,13,0,6,9,12,11,8,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165641 : Forces 14 118 15 [1,3,13,14,6,9,12,11,8,10,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step165642 : Forces 14 118 15 [1,3,13,0,6,9,12,11,8,10,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step141698 : Forces 14 118 14 [1,3,13,0,6,9,12,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step165640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141699 : Forces 14 118 14 [1,3,0,13,6,9,12,11,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step141700 : Forces 14 118 14 [1,3,0,0,6,9,12,11,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step101247 : Forces 14 118 13 [1,3,0,0,6,9,12,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step141697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141698⟩, step141699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101248 : Forces 14 118 13 [1,3,0,0,6,9,0,11,8,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59032 : Forces 14 118 12 [1,3,0,0,6,9,0,11,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step101244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101245⟩, step101246⟩, True.intro⟩, True.intro⟩, step101247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59033 : Forces 14 118 12 [1,3,0,0,6,9,0,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31887 : Forces 14 118 11 [1,3,0,0,6,9,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step59028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59029⟩, step59030⟩, True.intro⟩, True.intro⟩, step59031⟩, step59032⟩, True.intro⟩, True.intro⟩, step59033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31888 : Forces 14 118 11 [1,3,0,0,6,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step17347 : Forces 14 118 10 [1,3,0,0,6,9,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step31882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31883⟩, step31884⟩, True.intro⟩, True.intro⟩, step31885⟩, step31886⟩, True.intro⟩, step31887⟩, step31888⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
