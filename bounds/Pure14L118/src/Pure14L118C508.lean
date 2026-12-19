import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32834 : Forces 14 118 11 [1,3,9,0,8,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step32835 : Forces 14 118 11 [1,3,9,10,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step62358 : Forces 14 118 12 [1,3,9,0,8,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step62359 : Forces 14 118 12 [1,3,9,11,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step166984 : Forces 14 118 15 [1,3,9,0,8,10,11,0,6,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step166985 : Forces 14 118 15 [1,3,9,14,8,10,11,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6cd524a948389418420a),(834,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step176947 : Forces 14 118 16 [1,3,9,0,8,10,11,14,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176948 : Forces 14 118 16 [1,3,9,15,8,10,11,14,6,0,0,5,2] [] Required := by
  refine collision 1 5 5 8 35 ?_
  decide +kernel

theorem step176949 : Forces 14 118 16 [1,3,9,0,8,10,11,14,6,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176950 : Forces 14 118 16 [1,3,9,0,8,10,11,14,6,0,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166986 : Forces 14 118 15 [1,3,9,0,8,10,11,14,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step176947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176949⟩, step176950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176951 : Forces 14 118 16 [1,3,9,0,8,10,11,0,6,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176952 : Forces 14 118 16 [1,3,9,15,8,10,11,0,6,14,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step176953 : Forces 14 118 16 [1,3,9,0,8,10,11,15,6,14,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176954 : Forces 14 118 16 [1,3,9,0,8,10,11,0,6,14,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166987 : Forces 14 118 15 [1,3,9,0,8,10,11,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step176951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176953⟩, True.intro⟩, True.intro⟩, step176954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166988 : Forces 14 118 15 [1,3,9,0,8,10,11,0,6,0,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step147547 : Forces 14 118 14 [1,3,9,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step166984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166986⟩, True.intro⟩, step166987⟩, step166988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108202 : Forces 14 118 13 [1,3,9,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step147547
  decide +kernel

theorem step62360 : Forces 14 118 12 [1,3,9,0,8,10,11,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step108202
  decide +kernel

theorem step62361 : Forces 14 118 12 [1,3,9,0,8,10,0,11,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step62362 : Forces 14 118 12 [1,3,9,0,8,10,0,0,6,11,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad644739c2108)] ?_
  decide +kernel

theorem step62363 : Forces 14 118 12 [1,3,9,0,8,10,0,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32836 : Forces 14 118 11 [1,3,9,0,8,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62359⟩, True.intro⟩, True.intro⟩, step62360⟩, step62361⟩, True.intro⟩, step62362⟩, step62363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62364 : Forces 14 118 12 [1,3,9,0,8,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step62365 : Forces 14 118 12 [1,3,9,11,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 10000 [(189,p 0x6db35492a520e4c83143988),(377,p 0x6db31492a520e4c83143988),(189,p 0x6db31492a520e4c73143988),(94,p 0x36d94a493250722398a),(283,p 0x36c94a493250722398a),(283,p 0x36c94a49325071e398a),(94,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step166989 : Forces 14 118 15 [1,3,9,0,8,11,10,0,6,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step166990 : Forces 14 118 15 [1,3,9,14,8,11,10,0,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6cd524a948389418420a),(834,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step176955 : Forces 14 118 16 [1,3,9,0,8,11,10,14,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176956 : Forces 14 118 16 [1,3,9,15,8,11,10,14,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step176957 : Forces 14 118 16 [1,3,9,0,8,11,10,14,6,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176958 : Forces 14 118 16 [1,3,9,0,8,11,10,14,6,0,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166991 : Forces 14 118 15 [1,3,9,0,8,11,10,14,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step176955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176957⟩, step176958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176959 : Forces 14 118 16 [1,3,9,0,8,11,10,0,6,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176960 : Forces 14 118 16 [1,3,9,15,8,11,10,0,6,14,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step176961 : Forces 14 118 16 [1,3,9,0,8,11,10,15,6,14,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176962 : Forces 14 118 16 [1,3,9,0,8,11,10,0,6,14,15,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step166992 : Forces 14 118 15 [1,3,9,0,8,11,10,0,6,14,0,5,2] [] Required := by
  refine splitGap ?_ step176959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176961⟩, True.intro⟩, True.intro⟩, step176962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166993 : Forces 14 118 15 [1,3,9,0,8,11,10,0,6,0,14,5,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step147548 : Forces 14 118 14 [1,3,9,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step166989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166991⟩, True.intro⟩, step166992⟩, step166993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108203 : Forces 14 118 13 [1,3,9,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step147548
  decide +kernel

theorem step62366 : Forces 14 118 12 [1,3,9,0,8,11,10,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step108203
  decide +kernel

theorem step62367 : Forces 14 118 12 [1,3,9,0,8,0,10,11,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step62368 : Forces 14 118 12 [1,3,9,0,8,0,10,0,6,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step62369 : Forces 14 118 12 [1,3,9,0,8,0,10,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step32837 : Forces 14 118 11 [1,3,9,0,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62365⟩, True.intro⟩, step62366⟩, True.intro⟩, step62367⟩, True.intro⟩, step62368⟩, step62369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32838 : Forces 14 118 11 [1,3,9,0,8,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step32839 : Forces 14 118 11 [1,3,9,0,8,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255344731468a41852082902),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step32840 : Forces 14 118 11 [1,3,9,0,8,0,0,0,6,0,10,5,2] [] Required := by
  refine priced 9998 [(833,p 0x366a9255344731468a41852082902),(2500,p 0x14a5133c63182108)] ?_
  decide +kernel

theorem step17545 : Forces 14 118 10 [1,3,9,0,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32835⟩, True.intro⟩, step32836⟩, step32837⟩, step32838⟩, True.intro⟩, step32839⟩, step32840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32841 : Forces 14 118 11 [1,3,0,9,8,0,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step32842 : Forces 14 118 11 [1,3,10,9,8,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step62370 : Forces 14 118 12 [1,3,0,9,8,10,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step62371 : Forces 14 118 12 [1,3,11,9,8,10,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step108204 : Forces 14 118 13 [1,3,0,9,8,10,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108205 : Forces 14 118 13 [1,3,12,9,8,10,11,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step108206 : Forces 14 118 13 [1,3,0,9,8,10,11,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108207 : Forces 14 118 13 [1,3,0,9,8,10,11,0,6,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step108208 : Forces 14 118 13 [1,3,0,9,8,10,11,0,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step62372 : Forces 14 118 12 [1,3,0,9,8,10,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108205⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108206⟩, True.intro⟩, step108207⟩, step108208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62373 : Forces 14 118 12 [1,3,0,9,8,10,0,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step62374 : Forces 14 118 12 [1,3,0,9,8,10,0,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step62375 : Forces 14 118 12 [1,3,0,9,8,10,0,0,6,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32843 : Forces 14 118 11 [1,3,0,9,8,10,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62372⟩, step62373⟩, True.intro⟩, step62374⟩, step62375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62376 : Forces 14 118 12 [1,3,0,9,8,0,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step62377 : Forces 14 118 12 [1,3,11,9,8,0,10,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step108209 : Forces 14 118 13 [1,3,0,9,8,11,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108210 : Forces 14 118 13 [1,3,12,9,8,11,10,0,6,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step108211 : Forces 14 118 13 [1,3,0,9,8,11,10,12,6,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step108212 : Forces 14 118 13 [1,3,0,9,8,11,10,0,6,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step108213 : Forces 14 118 13 [1,3,0,9,8,11,10,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62378 : Forces 14 118 12 [1,3,0,9,8,11,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108211⟩, True.intro⟩, step108212⟩, step108213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62379 : Forces 14 118 12 [1,3,0,9,8,0,10,11,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step62380 : Forces 14 118 12 [1,3,0,9,8,0,10,0,6,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step108214 : Forces 14 118 13 [1,3,0,9,8,0,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108215 : Forces 14 118 13 [1,3,12,9,8,0,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147549 : Forces 14 118 14 [1,3,0,9,8,12,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147550 : Forces 14 118 14 [1,3,13,9,8,12,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147551 : Forces 14 118 14 [1,3,0,9,8,12,10,13,6,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step147552 : Forces 14 118 14 [1,3,0,9,8,12,10,0,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step108216 : Forces 14 118 13 [1,3,0,9,8,12,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147551⟩, True.intro⟩, step147552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108217 : Forces 14 118 13 [1,3,0,9,8,0,10,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108218 : Forces 14 118 13 [1,3,0,9,8,0,10,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62381 : Forces 14 118 12 [1,3,0,9,8,0,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108215⟩, True.intro⟩, True.intro⟩, step108216⟩, True.intro⟩, step108217⟩, True.intro⟩, step108218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32844 : Forces 14 118 11 [1,3,0,9,8,0,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62377⟩, True.intro⟩, True.intro⟩, step62378⟩, True.intro⟩, step62379⟩, True.intro⟩, step62380⟩, step62381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62382 : Forces 14 118 12 [1,3,0,9,8,0,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step62383 : Forces 14 118 12 [1,3,11,9,8,0,0,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step108219 : Forces 14 118 13 [1,3,0,9,8,11,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108220 : Forces 14 118 13 [1,3,12,9,8,11,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108221 : Forces 14 118 13 [1,3,0,9,8,11,12,10,6,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step108222 : Forces 14 118 13 [1,3,0,9,8,11,0,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step108223 : Forces 14 118 13 [1,3,0,9,8,11,0,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62384 : Forces 14 118 12 [1,3,0,9,8,11,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108221⟩, True.intro⟩, True.intro⟩, step108222⟩, step108223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108224 : Forces 14 118 13 [1,3,0,9,8,0,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step108225 : Forces 14 118 13 [1,3,12,9,8,0,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step147553 : Forces 14 118 14 [1,3,0,9,8,12,11,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step147554 : Forces 14 118 14 [1,3,13,9,8,12,11,10,6,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147555 : Forces 14 118 14 [1,3,0,9,8,12,11,10,6,13,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step147556 : Forces 14 118 14 [1,3,0,9,8,12,11,10,6,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108226 : Forces 14 118 13 [1,3,0,9,8,12,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147555⟩, step147556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108227 : Forces 14 118 13 [1,3,0,9,8,0,11,10,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step108228 : Forces 14 118 13 [1,3,0,9,8,0,11,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step62385 : Forces 14 118 12 [1,3,0,9,8,0,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108225⟩, True.intro⟩, True.intro⟩, step108226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108227⟩, step108228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62386 : Forces 14 118 12 [1,3,0,9,8,0,0,10,6,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step62387 : Forces 14 118 12 [1,3,0,9,8,0,0,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32845 : Forces 14 118 11 [1,3,0,9,8,0,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62383⟩, True.intro⟩, True.intro⟩, step62384⟩, step62385⟩, True.intro⟩, True.intro⟩, step62386⟩, step62387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32846 : Forces 14 118 11 [1,3,0,9,8,0,0,0,6,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step32847 : Forces 14 118 11 [1,3,0,9,8,0,0,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17546 : Forces 14 118 10 [1,3,0,9,8,0,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32842⟩, True.intro⟩, True.intro⟩, step32843⟩, step32844⟩, step32845⟩, True.intro⟩, step32846⟩, step32847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32848 : Forces 14 118 11 [1,3,0,0,8,9,0,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step62388 : Forces 14 118 12 [1,3,10,0,8,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step62389 : Forces 14 118 12 [1,3,10,11,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step108229 : Forces 14 118 13 [1,3,10,0,8,9,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108230 : Forces 14 118 13 [1,3,10,12,8,9,11,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step176963 : Forces 14 118 16 [1,3,10,0,8,9,11,12,6,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176964 : Forces 14 118 16 [1,3,10,15,8,9,11,12,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182805 : Forces 14 118 17 [1,3,10,0,8,9,11,12,6,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182806 : Forces 14 118 17 [1,3,10,16,8,9,11,12,6,15,0,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step182807 : Forces 14 118 17 [1,3,10,0,8,9,11,12,6,15,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176965 : Forces 14 118 16 [1,3,10,0,8,9,11,12,6,15,0,5,2] [] Required := by
  refine splitGap ?_ step182805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176966 : Forces 14 118 16 [1,3,10,0,8,9,11,12,6,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166994 : Forces 14 118 15 [1,3,10,0,8,9,11,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step176963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176965⟩, step176966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147557 : Forces 14 118 14 [1,3,10,0,8,9,11,12,6,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166994
  decide +kernel

theorem step108231 : Forces 14 118 13 [1,3,10,0,8,9,11,12,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147557
  decide +kernel

theorem step176967 : Forces 14 118 16 [1,3,10,0,8,9,11,0,6,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176968 : Forces 14 118 16 [1,3,10,15,8,9,11,0,6,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step182808 : Forces 14 118 17 [1,3,10,0,8,9,11,15,6,12,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182809 : Forces 14 118 17 [1,3,10,16,8,9,11,15,6,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step182810 : Forces 14 118 17 [1,3,10,0,8,9,11,15,6,12,16,5,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step176969 : Forces 14 118 16 [1,3,10,0,8,9,11,15,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step182808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176970 : Forces 14 118 16 [1,3,10,0,8,9,11,0,6,12,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166995 : Forces 14 118 15 [1,3,10,0,8,9,11,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step176967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176969⟩, True.intro⟩, True.intro⟩, step176970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147558 : Forces 14 118 14 [1,3,10,0,8,9,11,0,6,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166995
  decide +kernel

theorem step108232 : Forces 14 118 13 [1,3,10,0,8,9,11,0,6,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147558
  decide +kernel

theorem step108233 : Forces 14 118 13 [1,3,10,0,8,9,11,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62390 : Forces 14 118 12 [1,3,10,0,8,9,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108231⟩, True.intro⟩, step108232⟩, step108233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62391 : Forces 14 118 12 [1,3,10,0,8,9,0,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step62392 : Forces 14 118 12 [1,3,10,0,8,9,0,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step62393 : Forces 14 118 12 [1,3,10,0,8,9,0,0,6,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step32849 : Forces 14 118 11 [1,3,10,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62389⟩, True.intro⟩, True.intro⟩, step62390⟩, step62391⟩, True.intro⟩, step62392⟩, step62393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62394 : Forces 14 118 12 [1,3,0,10,8,9,0,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step62395 : Forces 14 118 12 [1,3,11,10,8,9,0,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step108234 : Forces 14 118 13 [1,3,0,10,8,9,11,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step108235 : Forces 14 118 13 [1,3,12,10,8,9,11,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step108236 : Forces 14 118 13 [1,3,0,10,8,9,11,12,6,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step108237 : Forces 14 118 13 [1,3,0,10,8,9,11,0,6,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step108238 : Forces 14 118 13 [1,3,0,10,8,9,11,0,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62396 : Forces 14 118 12 [1,3,0,10,8,9,11,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108236⟩, True.intro⟩, step108237⟩, step108238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62397 : Forces 14 118 12 [1,3,0,10,8,9,0,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step62398 : Forces 14 118 12 [1,3,0,10,8,9,0,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step62399 : Forces 14 118 12 [1,3,0,10,8,9,0,0,6,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32850 : Forces 14 118 11 [1,3,0,10,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62396⟩, step62397⟩, True.intro⟩, step62398⟩, step62399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62400 : Forces 14 118 12 [1,3,0,0,8,9,10,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step108239 : Forces 14 118 13 [1,3,11,0,8,9,10,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step108240 : Forces 14 118 13 [1,3,11,12,8,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step147559 : Forces 14 118 14 [1,3,11,0,8,9,10,12,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step147560 : Forces 14 118 14 [1,3,11,13,8,9,10,12,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step147561 : Forces 14 118 14 [1,3,11,0,8,9,10,12,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step147562 : Forces 14 118 14 [1,3,11,0,8,9,10,12,6,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step108241 : Forces 14 118 13 [1,3,11,0,8,9,10,12,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147561⟩, step147562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147563 : Forces 14 118 14 [1,3,11,0,8,9,10,0,6,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step147564 : Forces 14 118 14 [1,3,11,13,8,9,10,0,6,12,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step147565 : Forces 14 118 14 [1,3,11,0,8,9,10,13,6,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147566 : Forces 14 118 14 [1,3,11,0,8,9,10,0,6,12,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step108242 : Forces 14 118 13 [1,3,11,0,8,9,10,0,6,12,0,5,2] [] Required := by
  refine splitGap ?_ step147563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147565⟩, True.intro⟩, True.intro⟩, step147566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108243 : Forces 14 118 13 [1,3,11,0,8,9,10,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62401 : Forces 14 118 12 [1,3,11,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108241⟩, True.intro⟩, step108242⟩, step108243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62402 : Forces 14 118 12 [1,3,0,11,8,9,10,0,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step62403 : Forces 14 118 12 [1,3,0,0,8,9,10,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step62404 : Forces 14 118 12 [1,3,0,0,8,9,10,0,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step108244 : Forces 14 118 13 [1,3,0,0,8,9,10,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step108245 : Forces 14 118 13 [1,3,12,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147567 : Forces 14 118 14 [1,3,0,12,8,9,10,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147568 : Forces 14 118 14 [1,3,13,12,8,9,10,0,6,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147569 : Forces 14 118 14 [1,3,0,12,8,9,10,13,6,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147570 : Forces 14 118 14 [1,3,0,12,8,9,10,0,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step108246 : Forces 14 118 13 [1,3,0,12,8,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step147567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147569⟩, True.intro⟩, step147570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108247 : Forces 14 118 13 [1,3,0,0,8,9,10,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step108248 : Forces 14 118 13 [1,3,0,0,8,9,10,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step62405 : Forces 14 118 12 [1,3,0,0,8,9,10,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step108244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108245⟩, step108246⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108247⟩, True.intro⟩, step108248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32851 : Forces 14 118 11 [1,3,0,0,8,9,10,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62401⟩, step62402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62403⟩, True.intro⟩, step62404⟩, step62405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62406 : Forces 14 118 12 [1,3,0,0,8,9,0,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step108249 : Forces 14 118 13 [1,3,11,0,8,9,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step108250 : Forces 14 118 13 [1,3,11,12,8,9,0,10,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step147571 : Forces 14 118 14 [1,3,11,0,8,9,12,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step147572 : Forces 14 118 14 [1,3,11,13,8,9,12,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step147573 : Forces 14 118 14 [1,3,11,0,8,9,12,10,6,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step147574 : Forces 14 118 14 [1,3,11,0,8,9,12,10,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step108251 : Forces 14 118 13 [1,3,11,0,8,9,12,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step147571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147573⟩, step147574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108252 : Forces 14 118 13 [1,3,11,0,8,9,0,10,6,12,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step108253 : Forces 14 118 13 [1,3,11,0,8,9,0,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62407 : Forces 14 118 12 [1,3,11,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108250⟩, True.intro⟩, True.intro⟩, step108251⟩, True.intro⟩, True.intro⟩, step108252⟩, step108253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108254 : Forces 14 118 13 [1,3,0,11,8,9,0,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step108255 : Forces 14 118 13 [1,3,12,11,8,9,0,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108256 : Forces 14 118 13 [1,3,0,11,8,9,12,10,6,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step108257 : Forces 14 118 13 [1,3,0,11,8,9,0,10,6,12,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step108258 : Forces 14 118 13 [1,3,0,11,8,9,0,10,6,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step62408 : Forces 14 118 12 [1,3,0,11,8,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108256⟩, True.intro⟩, True.intro⟩, step108257⟩, step108258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108259 : Forces 14 118 13 [1,3,0,0,8,9,11,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step108260 : Forces 14 118 13 [1,3,12,0,8,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step108261 : Forces 14 118 13 [1,3,0,12,8,9,11,10,6,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step108262 : Forces 14 118 13 [1,3,0,0,8,9,11,10,6,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step108263 : Forces 14 118 13 [1,3,0,0,8,9,11,10,6,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62409 : Forces 14 118 12 [1,3,0,0,8,9,11,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step108259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108260⟩, step108261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108262⟩, step108263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62410 : Forces 14 118 12 [1,3,0,0,8,9,0,10,6,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step62411 : Forces 14 118 12 [1,3,0,0,8,9,0,10,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32852 : Forces 14 118 11 [1,3,0,0,8,9,0,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step62406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62407⟩, step62408⟩, True.intro⟩, True.intro⟩, step62409⟩, True.intro⟩, True.intro⟩, step62410⟩, step62411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62412 : Forces 14 118 12 [1,3,0,0,8,9,0,0,6,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step108264 : Forces 14 118 13 [1,3,11,0,8,9,0,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step108265 : Forces 14 118 13 [1,3,11,12,8,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step147575 : Forces 14 118 14 [1,3,11,0,8,9,12,0,6,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step147576 : Forces 14 118 14 [1,3,11,13,8,9,12,0,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147577 : Forces 14 118 14 [1,3,11,0,8,9,12,13,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step147578 : Forces 14 118 14 [1,3,11,0,8,9,12,0,6,10,13,5,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step108266 : Forces 14 118 13 [1,3,11,0,8,9,12,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step147575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147577⟩, True.intro⟩, True.intro⟩, step147578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108267 : Forces 14 118 13 [1,3,11,0,8,9,0,12,6,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step108268 : Forces 14 118 13 [1,3,11,0,8,9,0,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62413 : Forces 14 118 12 [1,3,11,0,8,9,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108265⟩, True.intro⟩, True.intro⟩, step108266⟩, step108267⟩, True.intro⟩, True.intro⟩, step108268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62414 : Forces 14 118 12 [1,3,0,11,8,9,0,0,6,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step108269 : Forces 14 118 13 [1,3,0,0,8,9,11,0,6,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108270 : Forces 14 118 13 [1,3,12,0,8,9,11,0,6,10,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step108271 : Forces 14 118 13 [1,3,0,12,8,9,11,0,6,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step108272 : Forces 14 118 13 [1,3,0,0,8,9,11,12,6,10,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step108273 : Forces 14 118 13 [1,3,0,0,8,9,11,0,6,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step62415 : Forces 14 118 12 [1,3,0,0,8,9,11,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step108269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108270⟩, step108271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108272⟩, True.intro⟩, True.intro⟩, step108273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62416 : Forces 14 118 12 [1,3,0,0,8,9,0,11,6,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step62417 : Forces 14 118 12 [1,3,0,0,8,9,0,0,6,10,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step32853 : Forces 14 118 11 [1,3,0,0,8,9,0,0,6,10,0,5,2] [] Required := by
  refine splitGap ?_ step62412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62413⟩, step62414⟩, True.intro⟩, True.intro⟩, step62415⟩, step62416⟩, True.intro⟩, True.intro⟩, step62417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32854 : Forces 14 118 11 [1,3,0,0,8,9,0,0,6,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17547 : Forces 14 118 10 [1,3,0,0,8,9,0,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step32848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32849⟩, step32850⟩, True.intro⟩, True.intro⟩, step32851⟩, step32852⟩, True.intro⟩, step32853⟩, step32854⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
