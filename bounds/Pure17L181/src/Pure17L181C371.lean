import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78823 : Forces 17 181 15 [1,3,8,0,10,0,6,0,0,13,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step78824 : Forces 17 181 15 [1,3,8,14,10,0,6,0,0,13,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step78825 : Forces 17 181 15 [1,3,8,0,10,14,6,0,0,13,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(85,p 0x86185062c6b146d92d0716830a41488e41872083902),(428,p 0x86185062c6b146572d0714830941488e41872083902),(1282,p 0x10b6c98c59544841c2108)] ?_
  decide +kernel

theorem step98672 : Forces 17 181 16 [1,3,8,0,10,0,6,14,0,13,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e54931478c41862083102),(4,p 0x86185062c6b1464b4a05a4e54831478c41862083102),(12,p 0x86184e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x8616cc62c63145ca4a04a4e44731458841842082102),(4,p 0x85b64c62c52523c63142108),(2,p 0x85b318c1294863182108)] ?_
  decide +kernel

theorem step98673 : Forces 17 181 16 [1,3,8,15,10,0,6,14,0,13,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c28316358a3262502d272a498a1cc40c61863083182),(4,p 0x430c28316358a325a502d272a418a1cc40c61863083182),(12,p 0x10c309cc58d628c96940a49c99062873103186),(8,p 0x430b66316318a2e5250252722398a),(4,p 0x42db2631629291e318a),(2,p 0x42d98c6094a4318c)] ?_
  decide +kernel

theorem step98674 : Forces 17 181 16 [1,3,8,0,10,15,6,14,0,13,9,0,0,0,5,2] [] Required := by
  refine priced 9996 [(571,p 0x430c28316358a325a502d2714930949488e41872083902),(286,p 0x42d98c6094a42108),(2286,p 0x1d6cc6304a52)] ?_
  decide +kernel

theorem step124200 : Forces 17 181 17 [1,3,8,0,10,0,6,14,15,13,9,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step124201 : Forces 17 181 17 [1,3,8,16,10,0,6,14,15,13,9,0,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 37 ?_
  decide +kernel

theorem step124202 : Forces 17 181 17 [1,3,8,0,10,16,6,14,15,13,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step152595 : Forces 17 181 18 [1,3,8,0,10,0,6,14,15,13,9,16,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step152596 : Forces 17 181 18 [1,3,8,17,10,0,6,14,15,13,9,16,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152597 : Forces 17 181 18 [1,3,8,0,10,17,6,14,15,13,9,16,0,0,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step152598 : Forces 17 181 18 [1,3,8,0,10,0,6,14,15,13,9,16,17,0,5,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step152599 : Forces 17 181 18 [1,3,8,0,10,0,6,14,15,13,9,16,0,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step124203 : Forces 17 181 17 [1,3,8,0,10,0,6,14,15,13,9,16,0,0,5,2] [] Required := by
  refine splitGap ?_ step152595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152596⟩, True.intro⟩, step152597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152598⟩, step152599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124204 : Forces 17 181 17 [1,3,8,0,10,0,6,14,15,13,9,0,16,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b1ac50d624631054931488e41872083902),(923,p 0x42839a6cd62c631444731458a41852082902),(2615,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step124205 : Forces 17 181 17 [1,3,8,0,10,0,6,14,15,13,9,0,0,16,5,2] [] Required := by
  refine priced 8 [(1,p 0x216cd62c631444831458a41852082902),(2,p 0x6cc630318c)] ?_
  decide +kernel

theorem step98675 : Forces 17 181 16 [1,3,8,0,10,0,6,14,15,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step124200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124201⟩, True.intro⟩, step124202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124203⟩, step124204⟩, step124205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124206 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,13,9,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step124207 : Forces 17 181 17 [1,3,8,16,10,0,6,14,0,13,9,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124208 : Forces 17 181 17 [1,3,8,0,10,16,6,14,0,13,9,15,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step152600 : Forces 17 181 18 [1,3,8,0,10,0,6,14,16,13,9,15,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step152601 : Forces 17 181 18 [1,3,8,17,10,0,6,14,16,13,9,15,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 38 ?_
  decide +kernel

theorem step152602 : Forces 17 181 18 [1,3,8,0,10,17,6,14,16,13,9,15,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step152603 : Forces 17 181 18 [1,3,8,0,10,0,6,14,16,13,9,15,17,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x2141cd20e61072c739454931488e41872083902),(85,p 0x42839a44731458a41852082902)] ?_
  decide +kernel

theorem step152604 : Forces 17 181 18 [1,3,8,0,10,0,6,14,16,13,9,15,0,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step124209 : Forces 17 181 17 [1,3,8,0,10,0,6,14,16,13,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step152600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152601⟩, True.intro⟩, step152602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152603⟩, step152604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152605 : Forces 17 181 18 [1,3,8,0,10,0,6,14,0,13,9,15,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e54931478c41862083102),(4,p 0x10a0e690730839664b4a05a4e54831478c41862083102),(12,p 0x10a0e690730739664b4a0524e4c831478c41852082902),(8,p 0x42839a5ca4a04a4e44731458841842082102),(4,p 0x1073852523c63142108),(2,p 0x41ce1294863182108)] ?_
  decide +kernel

theorem step152606 : Forces 17 181 18 [1,3,8,17,10,0,6,14,0,13,9,15,16,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d272a498a1cc40c61863083182),(4,p 0x850734839841cb325a502d272a418a1cc40c61863083182),(12,p 0x2141cd20e60e72cc96940a49c99062873103186),(8,p 0x2141cd2e5250252722398a),(4,p 0x839c29291e318a),(2,p 0x20e7094a4318c)] ?_
  decide +kernel

theorem step152607 : Forces 17 181 18 [1,3,8,0,10,17,6,14,0,13,9,15,16,0,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step152608 : Forces 17 181 18 [1,3,8,0,10,0,6,14,17,13,9,15,16,0,5,2] [] Required := by
  refine collision 7 9 11 13 31 ?_
  decide +kernel

theorem step152609 : Forces 17 181 18 [1,3,8,0,10,0,6,14,0,13,9,15,16,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step124210 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,13,9,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step152605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152606⟩, True.intro⟩, step152607⟩, True.intro⟩, True.intro⟩, step152608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124211 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,13,9,15,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step98676 : Forces 17 181 16 [1,3,8,0,10,0,6,14,0,13,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step124206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124207⟩, True.intro⟩, step124208⟩, True.intro⟩, True.intro⟩, step124209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124210⟩, step124211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124212 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,13,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e54931478c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e54831478c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x42839a6cc62c63145ca4a04a4e44731458841842082102),(4,p 0x839c64c62c52523c63142108),(2,p 0x839c318c1294863182108)] ?_
  decide +kernel

theorem step124213 : Forces 17 181 17 [1,3,8,16,10,0,6,14,0,13,9,0,15,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d272a498a1cc40c61863083182),(4,p 0x2141cd428316358a325a502d272a418a1cc40c61863083182),(12,p 0x85073509cc58d628c96940a49c99062873103186),(8,p 0x2141cd366316318a2e5250252722398a),(4,p 0x41ce32631629291e318a),(2,p 0x41ce18c6094a4318c)] ?_
  decide +kernel

theorem step124214 : Forces 17 181 17 [1,3,8,0,10,16,6,14,0,13,9,0,15,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step124215 : Forces 17 181 17 [1,3,8,0,10,0,6,14,16,13,9,0,15,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b1ac50d624631054931488e41872083902),(923,p 0x42839a6cd62c631444731458a41852082902),(2615,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step152610 : Forces 17 181 18 [1,3,8,0,10,0,6,14,0,13,9,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e54931478c41862083102),(4,p 0x10a0e690730839664b4a05a4e54831478c41862083102),(12,p 0x10a0e690730739664b4a0524e4c831478c41852082902),(8,p 0x42839a5ca4a04a4e44731458841842082102),(4,p 0x1073852523c63142108),(2,p 0x41ce1294863182108)] ?_
  decide +kernel

theorem step152611 : Forces 17 181 18 [1,3,8,17,10,0,6,14,0,13,9,16,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152612 : Forces 17 181 18 [1,3,8,0,10,17,6,14,0,13,9,16,15,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x10a0e690730839639ca3662502d2716930949488e41872083902)] ?_
  decide +kernel

theorem step152613 : Forces 17 181 18 [1,3,8,0,10,0,6,14,17,13,9,16,15,0,5,2] [] Required := by
  refine collision 7 9 11 13 31 ?_
  decide +kernel

theorem step152614 : Forces 17 181 18 [1,3,8,0,10,0,6,14,0,13,9,16,15,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step124216 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,13,9,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step152610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152611⟩, True.intro⟩, step152612⟩, True.intro⟩, True.intro⟩, step152613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124217 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,13,9,0,15,16,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd62c63145ca4a04a4e44731458a41852082902),(1,p 0x318c1294873182108),(2,p 0x18c6094a4318c)] ?_
  decide +kernel

theorem step98677 : Forces 17 181 16 [1,3,8,0,10,0,6,14,0,13,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step124212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124213⟩, True.intro⟩, step124214⟩, True.intro⟩, True.intro⟩, step124215⟩, True.intro⟩, True.intro⟩, step124216⟩, True.intro⟩, step124217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98678 : Forces 17 181 16 [1,3,8,0,10,0,6,14,0,13,9,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step78826 : Forces 17 181 15 [1,3,8,0,10,0,6,14,0,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98673⟩, True.intro⟩, step98674⟩, True.intro⟩, True.intro⟩, step98675⟩, True.intro⟩, True.intro⟩, step98676⟩, step98677⟩, step98678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98679 : Forces 17 181 16 [1,3,8,0,10,0,6,0,14,13,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step98680 : Forces 17 181 16 [1,3,8,15,10,0,6,0,14,13,9,0,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 36 ?_
  decide +kernel

theorem step98681 : Forces 17 181 16 [1,3,8,0,10,15,6,0,14,13,9,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430c28316358a1ac4972d0714830a41478e41872083902),(2,p 0x1d6cc6304210)] ?_
  decide +kernel

theorem step124218 : Forces 17 181 17 [1,3,8,0,10,0,6,15,14,13,9,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step124219 : Forces 17 181 17 [1,3,8,16,10,0,6,15,14,13,9,0,0,0,5,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step124220 : Forces 17 181 17 [1,3,8,0,10,16,6,15,14,13,9,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step152615 : Forces 17 181 18 [1,3,8,0,10,0,6,15,14,13,9,16,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step152616 : Forces 17 181 18 [1,3,8,17,10,0,6,15,14,13,9,16,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152617 : Forces 17 181 18 [1,3,8,0,10,17,6,15,14,13,9,16,0,0,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step152618 : Forces 17 181 18 [1,3,8,0,10,0,6,15,14,13,9,16,17,0,5,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step152619 : Forces 17 181 18 [1,3,8,0,10,0,6,15,14,13,9,16,0,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step124221 : Forces 17 181 17 [1,3,8,0,10,0,6,15,14,13,9,16,0,0,5,2] [] Required := by
  refine splitGap ?_ step152615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152616⟩, True.intro⟩, step152617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152618⟩, step152619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124222 : Forces 17 181 17 [1,3,8,0,10,0,6,15,14,13,9,0,16,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b1ac50d624631054931488e41872083902),(923,p 0x42839a6cd62c631444731458a41852082902),(2615,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step124223 : Forces 17 181 17 [1,3,8,0,10,0,6,15,14,13,9,0,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step98682 : Forces 17 181 16 [1,3,8,0,10,0,6,15,14,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step124218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124219⟩, True.intro⟩, step124220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124221⟩, step124222⟩, step124223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124224 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,13,9,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124225 : Forces 17 181 17 [1,3,8,16,10,0,6,0,14,13,9,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124226 : Forces 17 181 17 [1,3,8,0,10,16,6,0,14,13,9,15,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step124227 : Forces 17 181 17 [1,3,8,0,10,0,6,16,14,13,9,15,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step124228 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,13,9,15,16,0,5,2] [] Required := by
  refine priced 10002 [(536,p 0x10a0e690730839639ca325a0e54931478e41872083902),(178,p 0x2141cd2a4a0e44731458a41852082902),(1429,p 0xe7384210)] ?_
  decide +kernel

theorem step152620 : Forces 17 181 18 [1,3,8,0,10,0,6,0,14,13,9,15,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152621 : Forces 17 181 18 [1,3,8,17,10,0,6,0,14,13,9,15,0,16,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step152622 : Forces 17 181 18 [1,3,8,0,10,17,6,0,14,13,9,15,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152623 : Forces 17 181 18 [1,3,8,0,10,0,6,17,14,13,9,15,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step171091 : Forces 17 181 19 [1,3,8,0,10,0,6,0,14,13,9,15,17,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171092 : Forces 17 181 19 [1,3,8,18,10,0,6,0,14,13,9,15,17,16,5,2] [] Required := by
  refine collision 0 5 12 16 40 ?_
  decide +kernel

theorem step171093 : Forces 17 181 19 [1,3,8,0,10,18,6,0,14,13,9,15,17,16,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step171094 : Forces 17 181 19 [1,3,8,0,10,0,6,18,14,13,9,15,17,16,5,2] [] Required := by
  refine collision 6 9 12 15 38 ?_
  decide +kernel

theorem step152624 : Forces 17 181 18 [1,3,8,0,10,0,6,0,14,13,9,15,17,16,5,2] [] Required := by
  refine splitGap ?_ step171091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171092⟩, True.intro⟩, step171093⟩, True.intro⟩, step171094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124229 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,13,9,15,0,16,5,2] [] Required := by
  refine splitGap ?_ step152620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152621⟩, True.intro⟩, step152622⟩, True.intro⟩, step152623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98683 : Forces 17 181 16 [1,3,8,0,10,0,6,0,14,13,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step124224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124225⟩, True.intro⟩, step124226⟩, True.intro⟩, step124227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124228⟩, step124229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124230 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,13,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124231 : Forces 17 181 17 [1,3,8,16,10,0,6,0,14,13,9,0,15,0,5,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step124232 : Forces 17 181 17 [1,3,8,0,10,16,6,0,14,13,9,0,15,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step124233 : Forces 17 181 17 [1,3,8,0,10,0,6,16,14,13,9,0,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step152625 : Forces 17 181 18 [1,3,8,0,10,0,6,0,14,13,9,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152626 : Forces 17 181 18 [1,3,8,17,10,0,6,0,14,13,9,16,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152627 : Forces 17 181 18 [1,3,8,0,10,17,6,0,14,13,9,16,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step152628 : Forces 17 181 18 [1,3,8,0,10,0,6,17,14,13,9,16,15,0,5,2] [] Required := by
  refine collision 7 9 11 13 31 ?_
  decide +kernel

theorem step152629 : Forces 17 181 18 [1,3,8,0,10,0,6,0,14,13,9,16,15,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step124234 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,13,9,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step152625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152626⟩, True.intro⟩, step152627⟩, True.intro⟩, step152628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124235 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,13,9,0,15,16,5,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step98684 : Forces 17 181 16 [1,3,8,0,10,0,6,0,14,13,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step124230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124231⟩, True.intro⟩, step124232⟩, True.intro⟩, step124233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124234⟩, True.intro⟩, step124235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98685 : Forces 17 181 16 [1,3,8,0,10,0,6,0,14,13,9,0,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step78827 : Forces 17 181 15 [1,3,8,0,10,0,6,0,14,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98680⟩, True.intro⟩, step98681⟩, True.intro⟩, step98682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98683⟩, step98684⟩, step98685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98686 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,13,9,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step98687 : Forces 17 181 16 [1,3,8,15,10,0,6,0,0,13,9,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step98688 : Forces 17 181 16 [1,3,8,0,10,15,6,0,0,13,9,14,0,0,5,2] [] Required := by
  refine priced 10007 [(139,p 0x430a0d6106ac83546d9310716830a41489041872083902),(278,p 0x430a0d6106ac83546d92d0714830941488e41872083902),(139,p 0x430a0d6106ac73546d72d0714830941478e41872083902),(555,p 0x109ad69544841c2108),(278,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step124236 : Forces 17 181 17 [1,3,8,0,10,0,6,15,0,13,9,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step124237 : Forces 17 181 17 [1,3,8,16,10,0,6,15,0,13,9,14,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d272a498a1cc40c61863083182),(4,p 0x218506b0835635aa325a502d272a418a1cc40c61863083182),(12,p 0x86141ac1cd58d6a8c96940a49c99062873103186),(8,p 0x86135ac2e5250252722398a),(4,p 0x426b5a29291e318a),(2,p 0x109ad6894a4318c)] ?_
  decide +kernel

theorem step124238 : Forces 17 181 17 [1,3,8,0,10,16,6,15,0,13,9,14,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step124239 : Forces 17 181 17 [1,3,8,0,10,0,6,15,16,13,9,14,0,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x86141ac20d58e6a86b5254931488e41872083902),(85,p 0x2184d6b06b5644731458a41852082902),(678,p 0x3a6b5a)] ?_
  decide +kernel

theorem step124240 : Forces 17 181 17 [1,3,8,0,10,0,6,15,0,13,9,14,16,0,5,2] [] Required := by
  refine priced 9996 [(508,p 0x2141cd20e61072c83946cc4a0624e54931488e41872083902),(170,p 0x85073473985ca4a04a4e44731458a41852082902),(847,p 0xe7384a52)] ?_
  decide +kernel

theorem step124241 : Forces 17 181 17 [1,3,8,0,10,0,6,15,0,13,9,14,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98689 : Forces 17 181 16 [1,3,8,0,10,0,6,15,0,13,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step124236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124237⟩, True.intro⟩, step124238⟩, True.intro⟩, True.intro⟩, step124239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124240⟩, step124241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124242 : Forces 17 181 17 [1,3,8,0,10,0,6,0,15,13,9,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124243 : Forces 17 181 17 [1,3,8,16,10,0,6,0,15,13,9,14,0,0,5,2] [] Required := by
  refine collision 1 5 8 11 37 ?_
  decide +kernel

theorem step124244 : Forces 17 181 17 [1,3,8,0,10,16,6,0,15,13,9,14,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step124245 : Forces 17 181 17 [1,3,8,0,10,0,6,16,15,13,9,14,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step124246 : Forces 17 181 17 [1,3,8,0,10,0,6,0,15,13,9,14,16,0,5,2] [] Required := by
  refine priced 10002 [(536,p 0x10a0e690730839639ca325a0e54931478e41872083902),(178,p 0x2141cd2a4a0e44731458a41852082902),(1429,p 0xe7384210)] ?_
  decide +kernel

theorem step124247 : Forces 17 181 17 [1,3,8,0,10,0,6,0,15,13,9,14,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98690 : Forces 17 181 16 [1,3,8,0,10,0,6,0,15,13,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step124242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124243⟩, True.intro⟩, step124244⟩, True.intro⟩, step124245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124246⟩, step124247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98691 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,13,9,14,15,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x42839a41cc20e590728db2620e54931488e41872083902),(1,p 0x10a0e68e730baa4a0e44731458a41852082902),(2,p 0x739c4c8420318c),(1,p 0x39ce264210)] ?_
  decide +kernel

theorem step98692 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,13,9,14,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step78828 : Forces 17 181 15 [1,3,8,0,10,0,6,0,0,13,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step98686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98687⟩, True.intro⟩, step98688⟩, True.intro⟩, step98689⟩, step98690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98691⟩, step98692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98693 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,13,9,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step98694 : Forces 17 181 16 [1,3,8,15,10,0,6,0,0,13,9,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step98695 : Forces 17 181 16 [1,3,8,0,10,15,6,0,0,13,9,0,14,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42839a85062c73146d72d0714830941478e41872083902),(588,p 0x41ce18c61544841c2108),(589,p 0x739c318c264210)] ?_
  decide +kernel

theorem step124248 : Forces 17 181 17 [1,3,8,0,10,0,6,15,0,13,9,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e54931478c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e54831478c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e4c831478c41852082902),(8,p 0x42839a6cc62c63145ca4a04a4e44731458841842082102),(4,p 0x839c64c62c52523c63142108),(2,p 0x839c318c1294863182108)] ?_
  decide +kernel

theorem step124249 : Forces 17 181 17 [1,3,8,16,10,0,6,15,0,13,9,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d272a498a1cc40c61863083182),(4,p 0x2141cd428316358a325a502d272a418a1cc40c61863083182),(12,p 0x85073509cc58d628c96940a49c99062873103186),(8,p 0x2141cd366316318a2e5250252722398a),(4,p 0x41ce32631629291e318a),(2,p 0x41ce18c6094a4318c)] ?_
  decide +kernel

theorem step124250 : Forces 17 181 17 [1,3,8,0,10,16,6,15,0,13,9,0,14,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step124251 : Forces 17 181 17 [1,3,8,0,10,0,6,15,16,13,9,0,14,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b1ac50d624631054931488e41872083902),(923,p 0x42839a6cd62c631444731458a41852082902),(2615,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step152630 : Forces 17 181 18 [1,3,8,0,10,0,6,15,0,13,9,16,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e54931478c41862083102),(4,p 0x10a0e690730839664b4a05a4e54831478c41862083102),(12,p 0x10a0e690730739664b4a0524e4c831478c41852082902),(8,p 0x42839a5ca4a04a4e44731458841842082102),(4,p 0x1073852523c63142108),(2,p 0x41ce1294863182108)] ?_
  decide +kernel

theorem step152631 : Forces 17 181 18 [1,3,8,17,10,0,6,15,0,13,9,16,14,0,5,2] [] Required := by
  refine collision 0 5 10 13 39 ?_
  decide +kernel

theorem step152632 : Forces 17 181 18 [1,3,8,0,10,17,6,15,0,13,9,16,14,0,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step152633 : Forces 17 181 18 [1,3,8,0,10,0,6,15,17,13,9,16,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 30 ?_
  decide +kernel

theorem step152634 : Forces 17 181 18 [1,3,8,0,10,0,6,15,0,13,9,16,14,17,5,2] [] Required := by
  refine collision 9 11 13 15 22 ?_
  decide +kernel

theorem step124252 : Forces 17 181 17 [1,3,8,0,10,0,6,15,0,13,9,16,14,0,5,2] [] Required := by
  refine splitGap ?_ step152630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152631⟩, True.intro⟩, step152632⟩, True.intro⟩, True.intro⟩, step152633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124253 : Forces 17 181 17 [1,3,8,0,10,0,6,15,0,13,9,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step98696 : Forces 17 181 16 [1,3,8,0,10,0,6,15,0,13,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step124248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124249⟩, True.intro⟩, step124250⟩, True.intro⟩, True.intro⟩, step124251⟩, True.intro⟩, True.intro⟩, step124252⟩, True.intro⟩, step124253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98697 : Forces 17 181 16 [1,3,8,0,10,0,6,0,15,13,9,0,14,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x42839a85062c73143589325a0e54931478e41872083902),(1,p 0x2141cd3a6b16318a2a4a0e44731458a41852082902),(2,p 0x2141cd366b16318a2a4a0e44731458a41852082902),(8,p 0x39ce18c608420318c)] ?_
  decide +kernel

theorem step98698 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,13,9,15,14,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x42839a41cc20e590728db2620e54931488e41872083902),(1,p 0x10a0e68e730baa4a0e44731458a41852082902),(2,p 0x739c4c8420318c),(1,p 0x39ce264210)] ?_
  decide +kernel

theorem step98699 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,13,9,0,14,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step78829 : Forces 17 181 15 [1,3,8,0,10,0,6,0,0,13,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step98693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98694⟩, True.intro⟩, step98695⟩, True.intro⟩, step98696⟩, step98697⟩, True.intro⟩, True.intro⟩, step98698⟩, True.intro⟩, step98699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78830 : Forces 17 181 15 [1,3,8,0,10,0,6,0,0,13,9,0,0,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x42d9ac58c628baa4a0e44731458a41852082902),(1,p 0x1b64c62c99084073182108),(2,p 0x3663184c8420318c)] ?_
  decide +kernel

theorem step61925 : Forces 17 181 14 [1,3,8,0,10,0,6,0,0,13,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78824⟩, True.intro⟩, step78825⟩, True.intro⟩, step78826⟩, step78827⟩, True.intro⟩, True.intro⟩, step78828⟩, step78829⟩, step78830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78831 : Forces 17 181 15 [1,3,8,0,10,0,6,0,0,0,9,13,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36cb25a0e54931478c41862083102),(4,p 0x10c2835841ab36cae5a0e54831478c41862083102),(12,p 0x10c2835839ab36cae520e4c831478c41852082902),(8,p 0x86135ac32baa4a0e44731458841842082102),(4,p 0x2135ad2eaa2420e3c63142108),(2,p 0x2135ad2a99084063182108)] ?_
  decide +kernel

theorem step78832 : Forces 17 181 15 [1,3,8,14,10,0,6,0,0,0,9,13,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 22 ?_
  decide +kernel

theorem step78833 : Forces 17 181 15 [1,3,8,0,10,14,6,0,0,0,9,13,0,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x86141ac20d59d6d92d0714830941488e41872083902),(392,p 0x86141ac20d59b6572d0714830941478e41872083902),(392,p 0x426b5a5d344841c2108),(1177,p 0x74d6b4aa64210),(392,p 0x39ce2a4a52)] ?_
  decide +kernel

theorem step98700 : Forces 17 181 16 [1,3,8,0,10,0,6,14,0,0,9,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b64c4a05a4e54931478c41862083102),(4,p 0x86141ac20d59b64b4a05a4e54831478c41862083102),(12,p 0x86141ac1cd59b64b4a0524e4c831478c41852082902),(8,p 0x4309ad6195ca4a04a4e44731458841842082102),(4,p 0x2135ad2e52523c63142108),(2,p 0x84d6b4a9294863182108)] ?_
  decide +kernel

theorem step98701 : Forces 17 181 16 [1,3,8,15,10,0,6,14,0,0,9,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acdb262502d272a498a1cc40c61863083182),(4,p 0x430a0d6106acdb25a502d272a418a1cc40c61863083182),(12,p 0x10c2835839ab36c96940a49c99062873103186),(8,p 0x2184d6b0cae5250252722398a),(4,p 0x109ad69729291e318a),(2,p 0x426b5a5494a4318c)] ?_
  decide +kernel

theorem step98702 : Forces 17 181 16 [1,3,8,0,10,15,6,14,0,0,9,13,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x430a0d6106acdb262502d2714930949488e41872083902),(555,p 0x426b5a5494a42108),(1667,p 0x1d35ad2a4a52),(555,p 0xd6b45294)] ?_
  decide +kernel

theorem step124254 : Forces 17 181 17 [1,3,8,0,10,0,6,14,15,0,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step124255 : Forces 17 181 17 [1,3,8,16,10,0,6,14,15,0,9,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b083566cc52462902d472a498a1cc40c61863083182),(4,p 0x218506b083566cc5245a902d472a418a1cc40c61863083182),(12,p 0x86141ac1cd59b314916a40a51c99062873103186),(8,p 0x86135ac325a92294822398a),(4,p 0x109ad69729491e318a),(2,p 0x109ad68a528318c)] ?_
  decide +kernel

theorem step124256 : Forces 17 181 17 [1,3,8,0,10,16,6,14,15,0,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124257 : Forces 17 181 17 [1,3,8,0,10,0,6,14,15,16,9,13,0,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x86141ac20d58e6a86b5254931488e41872083902),(85,p 0x2184d6b06b5644731458a41852082902),(678,p 0x3a6b5a)] ?_
  decide +kernel

theorem step124258 : Forces 17 181 17 [1,3,8,0,10,0,6,14,15,0,9,13,16,0,5,2] [] Required := by
  refine collision 7 9 11 13 29 ?_
  decide +kernel

theorem step152635 : Forces 17 181 18 [1,3,8,0,10,0,6,14,15,0,9,13,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x10a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x10a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x426b5864b524529044731458841842082102),(4,p 0x35ad2e52923c63142108),(2,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step152636 : Forces 17 181 18 [1,3,8,17,10,0,6,14,15,0,9,13,0,16,5,2] [] Required := by
  refine collision 0 4 7 9 29 ?_
  decide +kernel

theorem step152637 : Forces 17 181 18 [1,3,8,0,10,17,6,14,15,0,9,13,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step171095 : Forces 17 181 19 [1,3,8,0,10,0,6,14,15,17,9,13,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step171096 : Forces 17 181 19 [1,3,8,18,10,0,6,14,15,17,9,13,0,16,5,2] [] Required := by
  refine collision 1 5 9 12 39 ?_
  decide +kernel

theorem step171097 : Forces 17 181 19 [1,3,8,0,10,18,6,14,15,17,9,13,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b42108)] ?_
  decide +kernel

theorem step171098 : Forces 17 181 19 [1,3,8,0,10,0,6,14,15,17,9,13,18,16,5,2] [] Required := by
  refine collision 8 11 12 16 41 ?_
  decide +kernel

theorem step152638 : Forces 17 181 18 [1,3,8,0,10,0,6,14,15,17,9,13,0,16,5,2] [] Required := by
  refine splitGap ?_ step171095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171096⟩, True.intro⟩, step171097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152639 : Forces 17 181 18 [1,3,8,0,10,0,6,14,15,0,9,13,17,16,5,2] [] Required := by
  refine priced 13 [(1,p 0xd98a48b5205a8e4c931478c41862083102)] ?_
  decide +kernel

theorem step124259 : Forces 17 181 17 [1,3,8,0,10,0,6,14,15,0,9,13,0,16,5,2] [] Required := by
  refine splitGap ?_ step152635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152636⟩, True.intro⟩, step152637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152638⟩, True.intro⟩, True.intro⟩, step152639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98703 : Forces 17 181 16 [1,3,8,0,10,0,6,14,15,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124255⟩, True.intro⟩, step124256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124257⟩, True.intro⟩, True.intro⟩, step124258⟩, step124259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124260 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,15,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step124261 : Forces 17 181 17 [1,3,8,16,10,0,6,14,0,15,9,13,0,0,5,2] [] Required := by
  refine collision 1 5 9 12 37 ?_
  decide +kernel

theorem step124262 : Forces 17 181 17 [1,3,8,0,10,16,6,14,0,15,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124263 : Forces 17 181 17 [1,3,8,0,10,0,6,14,16,15,9,13,0,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x86141ac20d58e6a86b5254931488e41872083902),(85,p 0x2184d6b06b5644731458a41852082902),(678,p 0x3a6b5a)] ?_
  decide +kernel

theorem step124264 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,15,9,13,16,0,5,2] [] Required := by
  refine priced 9996 [(508,p 0x2141cd20e61072c83946cc4a0624e54931488e41872083902),(170,p 0x85073473985ca4a04a4e44731458a41852082902),(847,p 0xe7384a52)] ?_
  decide +kernel

theorem step124265 : Forces 17 181 17 [1,3,8,0,10,0,6,14,0,15,9,13,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step98704 : Forces 17 181 16 [1,3,8,0,10,0,6,14,0,15,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124261⟩, True.intro⟩, step124262⟩, True.intro⟩, True.intro⟩, step124263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124264⟩, step124265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98705 : Forces 17 181 16 [1,3,8,0,10,0,6,14,0,0,9,13,15,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x42839a41cc20e59b64b4a05a4e4c931478e41862083102),(435,p 0x42839a41cc1ce59b64b4a0524e4c831468a41852082902),(434,p 0x739c5494a4318c)] ?_
  decide +kernel

theorem step98706 : Forces 17 181 16 [1,3,8,0,10,0,6,14,0,0,9,13,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step78834 : Forces 17 181 15 [1,3,8,0,10,0,6,14,0,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98701⟩, True.intro⟩, step98702⟩, True.intro⟩, True.intro⟩, step98703⟩, step98704⟩, True.intro⟩, True.intro⟩, step98705⟩, step98706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98707 : Forces 17 181 16 [1,3,8,0,10,0,6,0,14,0,9,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step98708 : Forces 17 181 16 [1,3,8,15,10,0,6,0,14,0,9,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x430a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x10c2835839ab3662925ca41c99062873103186),(8,p 0x2184d6b0c96a495250722398a),(4,p 0x84d6b4b94a49121071e318a),(2,p 0x2135ad14a508420318c)] ?_
  decide +kernel

theorem step98709 : Forces 17 181 16 [1,3,8,0,10,15,6,0,14,0,9,13,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step124266 : Forces 17 181 17 [1,3,8,0,10,0,6,15,14,0,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step124267 : Forces 17 181 17 [1,3,8,16,10,0,6,15,14,0,9,13,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b083566cc52462902d472a498a1cc40c61863083182),(4,p 0x218506b083566cc5245a902d472a418a1cc40c61863083182),(12,p 0x86141ac1cd59b314916a40a51c99062873103186),(8,p 0x86135ac325a92294822398a),(4,p 0x109ad69729491e318a),(2,p 0x109ad68a528318c)] ?_
  decide +kernel

theorem step124268 : Forces 17 181 17 [1,3,8,0,10,16,6,15,14,0,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124269 : Forces 17 181 17 [1,3,8,0,10,0,6,15,14,16,9,13,0,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x86141ac20d58e6a86b5254931488e41872083902),(85,p 0x2184d6b06b5644731458a41852082902),(678,p 0x3a6b5a)] ?_
  decide +kernel

theorem step124270 : Forces 17 181 17 [1,3,8,0,10,0,6,15,14,0,9,13,16,0,5,2] [] Required := by
  refine collision 7 9 11 13 29 ?_
  decide +kernel

theorem step124271 : Forces 17 181 17 [1,3,8,0,10,0,6,15,14,0,9,13,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step98710 : Forces 17 181 16 [1,3,8,0,10,0,6,15,14,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124267⟩, True.intro⟩, step124268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124269⟩, True.intro⟩, True.intro⟩, step124270⟩, step124271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124272 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,15,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124273 : Forces 17 181 17 [1,3,8,16,10,0,6,0,14,15,9,13,0,0,5,2] [] Required := by
  refine collision 1 5 9 12 37 ?_
  decide +kernel

theorem step124274 : Forces 17 181 17 [1,3,8,0,10,16,6,0,14,15,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124275 : Forces 17 181 17 [1,3,8,0,10,0,6,16,14,15,9,13,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step124276 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,15,9,13,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step152640 : Forces 17 181 18 [1,3,8,0,10,0,6,0,14,15,9,13,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152641 : Forces 17 181 18 [1,3,8,17,10,0,6,0,14,15,9,13,0,16,5,2] [] Required := by
  refine collision 1 5 8 11 38 ?_
  decide +kernel

theorem step152642 : Forces 17 181 18 [1,3,8,0,10,17,6,0,14,15,9,13,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152643 : Forces 17 181 18 [1,3,8,0,10,0,6,17,14,15,9,13,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step152644 : Forces 17 181 18 [1,3,8,0,10,0,6,0,14,15,9,13,17,16,5,2] [] Required := by
  refine collision 8 11 12 15 38 ?_
  decide +kernel

theorem step124277 : Forces 17 181 17 [1,3,8,0,10,0,6,0,14,15,9,13,0,16,5,2] [] Required := by
  refine splitGap ?_ step152640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152641⟩, True.intro⟩, step152642⟩, True.intro⟩, step152643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98711 : Forces 17 181 16 [1,3,8,0,10,0,6,0,14,15,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124273⟩, True.intro⟩, step124274⟩, True.intro⟩, step124275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124276⟩, step124277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98712 : Forces 17 181 16 [1,3,8,0,10,0,6,0,14,0,9,13,15,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x42839a41cc20e59d3549325a0e54931478e41872083902),(397,p 0x42839a41cc20e59b31492e5a0e4c931478e41862083102),(79,p 0x2141cd1ce6192d492a4a0e44731458a41852082902),(1429,p 0x1ce70a5284210),(159,p 0xe7385294)] ?_
  decide +kernel

theorem step98713 : Forces 17 181 16 [1,3,8,0,10,0,6,0,14,0,9,13,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step78835 : Forces 17 181 15 [1,3,8,0,10,0,6,0,14,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98708⟩, True.intro⟩, step98709⟩, True.intro⟩, step98710⟩, True.intro⟩, step98711⟩, True.intro⟩, True.intro⟩, step98712⟩, step98713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98714 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,14,9,13,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step98715 : Forces 17 181 16 [1,3,8,15,10,0,6,0,0,14,9,13,0,0,5,2] [] Required := by
  refine collision 1 5 9 12 36 ?_
  decide +kernel

theorem step98716 : Forces 17 181 16 [1,3,8,0,10,15,6,0,0,14,9,13,0,0,5,2] [] Required := by
  refine priced 10007 [(139,p 0x430a0d6106ac83546d9310716830a41489041872083902),(278,p 0x430a0d6106ac83546d92d0714830941488e41872083902),(139,p 0x430a0d6106ac73546d72d0714830941478e41872083902),(555,p 0x109ad69544841c2108),(278,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step98717 : Forces 17 181 16 [1,3,8,0,10,0,6,15,0,14,9,13,0,0,5,2] [] Required := by
  refine priced 10004 [(449,p 0x430a0d6106ac7b546cc4a0624e54931488e41872083902),(256,p 0x2184e6b06b565ca4a04a4e44731458a41852082902),(321,p 0x2135ad1294873182108),(705,p 0x74d6b44a52),(256,p 0xe7384a52)] ?_
  decide +kernel

theorem step124278 : Forces 17 181 17 [1,3,8,0,10,0,6,0,15,14,9,13,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124279 : Forces 17 181 17 [1,3,8,16,10,0,6,0,15,14,9,13,0,0,5,2] [] Required := by
  refine collision 0 5 8 11 38 ?_
  decide +kernel

theorem step124280 : Forces 17 181 17 [1,3,8,0,10,16,6,0,15,14,9,13,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step124281 : Forces 17 181 17 [1,3,8,0,10,0,6,16,15,14,9,13,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 22 ?_
  decide +kernel

theorem step124282 : Forces 17 181 17 [1,3,8,0,10,0,6,0,15,14,9,13,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step124283 : Forces 17 181 17 [1,3,8,0,10,0,6,0,15,14,9,13,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98718 : Forces 17 181 16 [1,3,8,0,10,0,6,0,15,14,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step124278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124279⟩, True.intro⟩, step124280⟩, True.intro⟩, step124281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124282⟩, step124283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98719 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,14,9,13,15,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x42839a41cc20e590728db2620e54931488e41872083902),(1,p 0x10a0e68e730baa4a0e44731458a41852082902),(2,p 0x739c4c8420318c),(1,p 0x39ce264210)] ?_
  decide +kernel

theorem step98720 : Forces 17 181 16 [1,3,8,0,10,0,6,0,0,14,9,13,0,15,5,2] [] Required := by
  refine collision 10 12 13 16 22 ?_
  decide +kernel

theorem step78836 : Forces 17 181 15 [1,3,8,0,10,0,6,0,0,14,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step98714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98715⟩, True.intro⟩, step98716⟩, True.intro⟩, step98717⟩, step98718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98719⟩, step98720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78837 : Forces 17 181 15 [1,3,8,0,10,0,6,0,0,0,9,13,14,0,5,2] [] Required := by
  refine priced 9997 [(714,p 0x850734839841cb36cae5a0e4c931478e41862083102),(1429,p 0xe738aa64210)] ?_
  decide +kernel

theorem step78838 : Forces 17 181 15 [1,3,8,0,10,0,6,0,0,0,9,13,0,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x42735835ab32ba64a0e44731458a41852082902),(2,p 0xd6b4ba689083873182108),(1,p 0x1ad6954c8420318c)] ?_
  decide +kernel

theorem step61926 : Forces 17 181 14 [1,3,8,0,10,0,6,0,0,0,9,13,0,0,5,2] [] Required := by
  refine splitGap ?_ step78831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78832⟩, True.intro⟩, step78833⟩, True.intro⟩, step78834⟩, step78835⟩, step78836⟩, True.intro⟩, True.intro⟩, step78837⟩, step78838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61927 : Forces 17 181 14 [1,3,8,0,10,0,6,0,0,0,9,0,13,0,5,2] [] Required := by
  refine priced 10004 [(244,p 0x10a0e6a1418b3adb25a0e54931488e41872083902),(488,p 0x10a0e69d358b32baa4a0e44731458a41852082902),(244,p 0x10a0e69b358b32baa4a0e44731458a41852082902),(1951,p 0x39ce18c6154c8420318c)] ?_
  decide +kernel

theorem step61928 : Forces 17 181 14 [1,3,8,0,10,0,6,0,0,0,9,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a99084063182108)] ?_
  decide +kernel

theorem step8396 : Forces 17 181 11 [1,3,8,0,0,10,6,0,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10006 [(455,p 0x21861418b3adb25a0e2d062678e41872083902),(454,p 0x2185b358b32ba64a0e21061e58841842082102),(455,p 0x10b663185532108162108)] ?_
  decide +kernel

theorem step8397 : Forces 17 181 11 [1,3,8,0,0,0,6,10,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xeb663185494a46962108)] ?_
  decide +kernel

theorem step61929 : Forces 17 181 14 [1,3,8,0,0,0,6,0,10,0,9,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b36629264b41caa678c41862083102),(4,p 0x21861418b3662925cb41caa278c41862083102),(12,p 0x21861398b3662925ca41c9a278c41852082902),(8,p 0x2185b318b325a9254941c89e58841842082102),(4,p 0x216d9318b2e529244841c79a2108),(2,p 0x85b318c14a5084206962108)] ?_
  decide +kernel

theorem step61930 : Forces 17 181 14 [1,3,8,13,0,0,6,0,10,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(117,p 0x10c30a0c59b3549325a0e55320a40e51872883942),(877,p 0x10c2d9ac5992d492a4a0e4cf18a40a51852882942),(176,p 0x85d6cc62cb94a49325071e294a),(526,p 0x85d6cc62cb94a49121071e294a),(175,p 0x85b6cc62cb94a49121071e294a)] ?_
  decide +kernel

end Pure17L181
