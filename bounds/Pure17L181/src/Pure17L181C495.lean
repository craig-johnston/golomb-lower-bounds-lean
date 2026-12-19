import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step80604 : Forces 17 181 15 [1,3,8,0,0,13,0,6,0,9,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step80605 : Forces 17 181 15 [1,3,8,14,0,13,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x8616cd62c63145ca4a0990730f18a40a51852882942),(1429,p 0x85d6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step100708 : Forces 17 181 16 [1,3,8,0,14,13,0,6,0,9,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a0b94730939478c41862083102),(4,p 0x86185062c6b1464b4a0b94730839478c41862083102),(12,p 0x86184e62c6b1464b4a0a92730839478c41852082902),(8,p 0x8616cc62c63145ca4a0990730739458841842082102),(4,p 0x85b64c62c52524473982108),(2,p 0x85b318c12948739c2108)] ?_
  decide +kernel

theorem step100709 : Forces 17 181 16 [1,3,8,15,14,13,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step127134 : Forces 17 181 17 [1,3,8,0,14,13,15,6,0,9,10,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430c28316358a3262502d2714930949478c41862083102),(4,p 0x21861418b1ac5192d2816938a49878c41862083102),(12,p 0x21861398b1ac5192d2814938949878c41852082902),(8,p 0x10c2d98c58c628b94940949c58841842082102),(4,p 0x10b6c98c58a4a42108),(2,p 0x42d98c6094a42108)] ?_
  decide +kernel

theorem step127135 : Forces 17 181 17 [1,3,8,16,14,13,15,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 7 28 ?_
  decide +kernel

theorem step127136 : Forces 17 181 17 [1,3,8,0,14,13,15,6,16,9,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x430c28316418a1ac48c62078e41872083902),(129,p 0x430c28316398a1ac48c62078e41862083102),(42,p 0x21861398b1ac50c62478c41862083102),(428,p 0x21861358b1ac50c62468c41852082902),(256,p 0x10c2d98c58c62858a41842082102),(43,p 0x10bad98c58c62848841842082102),(299,p 0x216cc6302108),(171,p 0xeb66318)] ?_
  decide +kernel

theorem step154358 : Forces 17 181 18 [1,3,8,0,14,13,15,6,0,9,10,16,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154359 : Forces 17 181 18 [1,3,8,17,14,13,15,6,0,9,10,16,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 28 ?_
  decide +kernel

theorem step154360 : Forces 17 181 18 [1,3,8,0,14,13,15,6,17,9,10,16,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step171691 : Forces 17 181 19 [1,3,8,0,14,13,15,6,0,9,10,16,17,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step171692 : Forces 17 181 19 [1,3,8,18,14,13,15,6,0,9,10,16,17,0,5,2] [] Required := by
  refine collision 1 5 10 13 43 ?_
  decide +kernel

theorem step171693 : Forces 17 181 19 [1,3,8,0,14,13,15,6,18,9,10,16,17,0,5,2] [] Required := by
  refine collision 7 10 11 13 33 ?_
  decide +kernel

theorem step171694 : Forces 17 181 19 [1,3,8,0,14,13,15,6,0,9,10,16,17,18,5,2] [] Required := by
  refine collision 4 7 12 16 42 ?_
  decide +kernel

theorem step154361 : Forces 17 181 18 [1,3,8,0,14,13,15,6,0,9,10,16,17,0,5,2] [] Required := by
  refine splitGap ?_ step171691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171695 : Forces 17 181 19 [1,3,8,0,14,13,15,6,0,9,10,16,0,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d2714930949478c41862083102),(4,p 0x42835841ab1ad5192d2816938a49878c41862083102),(12,p 0x42835839ab1ad5192d2814938949878c41852082902),(8,p 0x84d6b0b94940949c58841842082102),(4,p 0x1ad68a4a42108),(2,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step171696 : Forces 17 181 19 [1,3,8,18,14,13,15,6,0,9,10,16,0,17,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step171697 : Forces 17 181 19 [1,3,8,0,14,13,15,6,18,9,10,16,0,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step171698 : Forces 17 181 19 [1,3,8,0,14,13,15,6,0,9,10,16,18,17,5,2] [] Required := by
  refine collision 4 7 12 16 42 ?_
  decide +kernel

theorem step154362 : Forces 17 181 18 [1,3,8,0,14,13,15,6,0,9,10,16,0,17,5,2] [] Required := by
  refine splitGap ?_ step171695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127137 : Forces 17 181 17 [1,3,8,0,14,13,15,6,0,9,10,16,0,0,5,2] [] Required := by
  refine splitGap ?_ step154358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154361⟩, step154362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154363 : Forces 17 181 18 [1,3,8,0,14,13,15,6,0,9,10,0,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154364 : Forces 17 181 18 [1,3,8,17,14,13,15,6,0,9,10,0,16,0,5,2] [] Required := by
  refine collision 1 4 5 7 28 ?_
  decide +kernel

theorem step154365 : Forces 17 181 18 [1,3,8,0,14,13,15,6,17,9,10,0,16,0,5,2] [] Required := by
  refine collision 4 7 7 11 42 ?_
  decide +kernel

theorem step154366 : Forces 17 181 18 [1,3,8,0,14,13,15,6,0,9,10,17,16,0,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step171699 : Forces 17 181 19 [1,3,8,0,14,13,15,6,0,9,10,0,16,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a3262502d2714930949478c41862083102),(4,p 0x21418b1ac5192d2816938a49878c41862083102),(12,p 0x21398b1ac5192d2814938949878c41852082902),(8,p 0xd98c58c628b94940949c58841842082102),(4,p 0xc98c58a4a42108),(2,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step171700 : Forces 17 181 19 [1,3,8,18,14,13,15,6,0,9,10,0,16,17,5,2] [] Required := by
  refine collision 2 5 12 16 40 ?_
  decide +kernel

theorem step171701 : Forces 17 181 19 [1,3,8,0,14,13,15,6,18,9,10,0,16,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step171702 : Forces 17 181 19 [1,3,8,0,14,13,15,6,0,9,10,18,16,17,5,2] [] Required := by
  refine collision 5 8 11 13 34 ?_
  decide +kernel

theorem step154367 : Forces 17 181 18 [1,3,8,0,14,13,15,6,0,9,10,0,16,17,5,2] [] Required := by
  refine splitGap ?_ step171699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171701⟩, True.intro⟩, True.intro⟩, step171702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127138 : Forces 17 181 17 [1,3,8,0,14,13,15,6,0,9,10,0,16,0,5,2] [] Required := by
  refine splitGap ?_ step154363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154365⟩, True.intro⟩, True.intro⟩, step154366⟩, True.intro⟩, step154367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127139 : Forces 17 181 17 [1,3,8,0,14,13,15,6,0,9,10,0,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step100710 : Forces 17 181 16 [1,3,8,0,14,13,15,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step127134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127136⟩, True.intro⟩, True.intro⟩, step127137⟩, step127138⟩, step127139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100711 : Forces 17 181 16 [1,3,8,0,14,13,0,6,15,9,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(586,p 0x430c28316358a18c48c620b94730939478c41862083102),(73,p 0x10c2d9ac58c628990730739468a41852082902),(220,p 0x10c2d98c58c628990730739458841842082102),(73,p 0x8616cc62c63144c839858841842082102),(257,p 0x42d98c60739c2108)] ?_
  decide +kernel

theorem step127140 : Forces 17 181 17 [1,3,8,0,14,13,0,6,0,9,10,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x430a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x10c26b585ca4a0990730739458841842082102),(4,p 0x84d6b452524473982108),(2,p 0x2135ad12948739c2108)] ?_
  decide +kernel

theorem step127141 : Forces 17 181 17 [1,3,8,16,14,13,0,6,0,9,10,15,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step154368 : Forces 17 181 18 [1,3,8,0,14,13,16,6,0,9,10,15,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154369 : Forces 17 181 18 [1,3,8,17,14,13,16,6,0,9,10,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154370 : Forces 17 181 18 [1,3,8,0,14,13,16,6,17,9,10,15,0,0,5,2] [] Required := by
  refine priced 10001 [(85,p 0x10c2835841ab20d50d6a478e41872083902),(129,p 0x10c2835841ab1cd50d6a478e41862083102),(42,p 0x86141ac1cd58d6a878c41862083102),(428,p 0x86141ac1ad58d6a868c41852082902),(256,p 0x2184d6b058a41842082102),(43,p 0x2174d6b048841842082102),(299,p 0x84d6b42108),(171,p 0x3a6b5a)] ?_
  decide +kernel

theorem step171703 : Forces 17 181 19 [1,3,8,0,14,13,16,6,0,9,10,15,17,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step171704 : Forces 17 181 19 [1,3,8,18,14,13,16,6,0,9,10,15,17,0,5,2] [] Required := by
  refine collision 3 5 11 13 32 ?_
  decide +kernel

theorem step171705 : Forces 17 181 19 [1,3,8,0,14,13,16,6,18,9,10,15,17,0,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step171706 : Forces 17 181 19 [1,3,8,0,14,13,16,6,0,9,10,15,17,18,5,2] [] Required := by
  refine collision 10 12 13 16 25 ?_
  decide +kernel

theorem step154371 : Forces 17 181 18 [1,3,8,0,14,13,16,6,0,9,10,15,17,0,5,2] [] Required := by
  refine splitGap ?_ step171703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154372 : Forces 17 181 18 [1,3,8,0,14,13,16,6,0,9,10,15,0,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step127142 : Forces 17 181 17 [1,3,8,0,14,13,16,6,0,9,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step154368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154371⟩, step154372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127143 : Forces 17 181 17 [1,3,8,0,14,13,0,6,16,9,10,15,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step127144 : Forces 17 181 17 [1,3,8,0,14,13,0,6,0,9,10,15,16,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6907307b9664c4a0b92730839468c41862083102),(834,p 0xe73839ce)] ?_
  decide +kernel

theorem step154373 : Forces 17 181 18 [1,3,8,0,14,13,0,6,0,9,10,15,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x10a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x426b585ca4a0990730739458841842082102),(4,p 0xd6b452524473982108),(2,p 0x35ad12948739c2108)] ?_
  decide +kernel

theorem step154374 : Forces 17 181 18 [1,3,8,17,14,13,0,6,0,9,10,15,0,16,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154375 : Forces 17 181 18 [1,3,8,0,14,13,17,6,0,9,10,15,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154376 : Forces 17 181 18 [1,3,8,0,14,13,0,6,17,9,10,15,0,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154377 : Forces 17 181 18 [1,3,8,0,14,13,0,6,0,9,10,15,17,16,5,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839468c41862083102)] ?_
  decide +kernel

theorem step127145 : Forces 17 181 17 [1,3,8,0,14,13,0,6,0,9,10,15,0,16,5,2] [] Required := by
  refine splitGap ?_ step154373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154374⟩, True.intro⟩, True.intro⟩, step154375⟩, True.intro⟩, step154376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100712 : Forces 17 181 16 [1,3,8,0,14,13,0,6,0,9,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step127140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127141⟩, True.intro⟩, True.intro⟩, step127142⟩, True.intro⟩, step127143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127144⟩, step127145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127146 : Forces 17 181 17 [1,3,8,0,14,13,0,6,0,9,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127147 : Forces 17 181 17 [1,3,8,16,14,13,0,6,0,9,10,0,15,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step154378 : Forces 17 181 18 [1,3,8,0,14,13,16,6,0,9,10,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154379 : Forces 17 181 18 [1,3,8,17,14,13,16,6,0,9,10,0,15,0,5,2] [] Required := by
  refine collision 0 4 5 7 29 ?_
  decide +kernel

theorem step154380 : Forces 17 181 18 [1,3,8,0,14,13,16,6,17,9,10,0,15,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x850734d9ac58c62858a41842082102)] ?_
  decide +kernel

theorem step154381 : Forces 17 181 18 [1,3,8,0,14,13,16,6,0,9,10,17,15,0,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step154382 : Forces 17 181 18 [1,3,8,0,14,13,16,6,0,9,10,0,15,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step127148 : Forces 17 181 17 [1,3,8,0,14,13,16,6,0,9,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step154378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154380⟩, True.intro⟩, True.intro⟩, step154381⟩, True.intro⟩, step154382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127149 : Forces 17 181 17 [1,3,8,0,14,13,0,6,16,9,10,0,15,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd427b16358a18c48c620b94730839468c41862083102),(1,p 0x850734d98c58c628990730739458841842082102)] ?_
  decide +kernel

theorem step154383 : Forces 17 181 18 [1,3,8,0,14,13,0,6,0,9,10,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a0b94730939478c41862083102),(4,p 0x10a0e690730839664b4a0b94730839478c41862083102),(12,p 0x10a0e690730739664b4a0a92730839478c41852082902),(8,p 0x42839a5ca4a0990730739458841842082102),(4,p 0x1073852524473982108),(2,p 0x41ce12948739c2108)] ?_
  decide +kernel

theorem step154384 : Forces 17 181 18 [1,3,8,17,14,13,0,6,0,9,10,16,15,0,5,2] [] Required := by
  refine collision 3 5 11 13 31 ?_
  decide +kernel

theorem step154385 : Forces 17 181 18 [1,3,8,0,14,13,17,6,0,9,10,16,15,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step154386 : Forces 17 181 18 [1,3,8,0,14,13,0,6,17,9,10,16,15,0,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step154387 : Forces 17 181 18 [1,3,8,0,14,13,0,6,0,9,10,16,15,17,5,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0b92730839468c41862083102)] ?_
  decide +kernel

theorem step127150 : Forces 17 181 17 [1,3,8,0,14,13,0,6,0,9,10,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step154383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154384⟩, True.intro⟩, True.intro⟩, step154385⟩, True.intro⟩, step154386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154388 : Forces 17 181 18 [1,3,8,0,14,13,0,6,0,9,10,0,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b1464c4a0b94730939478c41862083102),(4,p 0x85062c6b1464b4a0b94730839478c41862083102),(12,p 0x84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x6cc62c63145ca4a0990730739458841842082102),(4,p 0x64c62c52524473982108),(2,p 0x318c12948739c2108)] ?_
  decide +kernel

theorem step154389 : Forces 17 181 18 [1,3,8,17,14,13,0,6,0,9,10,0,15,16,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step154390 : Forces 17 181 18 [1,3,8,0,14,13,17,6,0,9,10,0,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step154391 : Forces 17 181 18 [1,3,8,0,14,13,0,6,17,9,10,0,15,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step154392 : Forces 17 181 18 [1,3,8,0,14,13,0,6,0,9,10,17,15,16,5,2] [] Required := by
  refine collision 9 12 12 15 36 ?_
  decide +kernel

theorem step127151 : Forces 17 181 17 [1,3,8,0,14,13,0,6,0,9,10,0,15,16,5,2] [] Required := by
  refine splitGap ?_ step154388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154389⟩, True.intro⟩, True.intro⟩, step154390⟩, True.intro⟩, step154391⟩, True.intro⟩, True.intro⟩, step154392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100713 : Forces 17 181 16 [1,3,8,0,14,13,0,6,0,9,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127147⟩, True.intro⟩, True.intro⟩, step127148⟩, True.intro⟩, step127149⟩, True.intro⟩, True.intro⟩, step127150⟩, True.intro⟩, step127151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100714 : Forces 17 181 16 [1,3,8,0,14,13,0,6,0,9,10,0,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step80606 : Forces 17 181 15 [1,3,8,0,14,13,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100709⟩, True.intro⟩, True.intro⟩, step100710⟩, True.intro⟩, step100711⟩, True.intro⟩, True.intro⟩, step100712⟩, step100713⟩, step100714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100715 : Forces 17 181 16 [1,3,8,0,0,13,14,6,0,9,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step100716 : Forces 17 181 16 [1,3,8,15,0,13,14,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 7 27 ?_
  decide +kernel

theorem step127152 : Forces 17 181 17 [1,3,8,0,15,13,14,6,0,9,10,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430c28316358a3262502d2714930949478c41862083102),(4,p 0x21861418b1ac5192d2816938a49878c41862083102),(12,p 0x21861398b1ac5192d2814938949878c41852082902),(8,p 0x10c2d98c58c628b94940949c58841842082102),(4,p 0x10b6c98c58a4a42108),(2,p 0x42d98c6094a42108)] ?_
  decide +kernel

theorem step127153 : Forces 17 181 17 [1,3,8,16,15,13,14,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 27 ?_
  decide +kernel

theorem step127154 : Forces 17 181 17 [1,3,8,0,15,13,14,6,16,9,10,0,0,0,5,2] [] Required := by
  refine priced 10002 [(85,p 0x430c28316418a1ac48c62078e41872083902),(129,p 0x430c28316398a1ac48c62078e41862083102),(42,p 0x21861398b1ac50c62478c41862083102),(428,p 0x21861358b1ac50c62468c41852082902),(256,p 0x10c2d98c58c62858a41842082102),(43,p 0x10bad98c58c62848841842082102),(299,p 0x216cc6302108),(171,p 0xeb66318)] ?_
  decide +kernel

theorem step127155 : Forces 17 181 17 [1,3,8,0,15,13,14,6,0,9,10,16,0,0,5,2] [] Required := by
  refine priced 10006 [(417,p 0x218506b0835641aa366a50312716930a49489041882084102),(1666,p 0xf9ad6894a42108),(417,p 0x74d6b44a52)] ?_
  decide +kernel

theorem step154393 : Forces 17 181 18 [1,3,8,0,15,13,14,6,0,9,10,0,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154394 : Forces 17 181 18 [1,3,8,17,15,13,14,6,0,9,10,0,16,0,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step154395 : Forces 17 181 18 [1,3,8,0,15,13,14,6,17,9,10,0,16,0,5,2] [] Required := by
  refine collision 4 7 7 11 42 ?_
  decide +kernel

theorem step154396 : Forces 17 181 18 [1,3,8,0,15,13,14,6,0,9,10,17,16,0,5,2] [] Required := by
  refine collision 5 8 11 13 33 ?_
  decide +kernel

theorem step154397 : Forces 17 181 18 [1,3,8,0,15,13,14,6,0,9,10,0,16,17,5,2] [] Required := by
  refine collision 5 8 12 14 33 ?_
  decide +kernel

theorem step127156 : Forces 17 181 17 [1,3,8,0,15,13,14,6,0,9,10,0,16,0,5,2] [] Required := by
  refine splitGap ?_ step154393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154395⟩, True.intro⟩, True.intro⟩, step154396⟩, True.intro⟩, step154397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127157 : Forces 17 181 17 [1,3,8,0,15,13,14,6,0,9,10,0,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step100717 : Forces 17 181 16 [1,3,8,0,15,13,14,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step127152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127154⟩, True.intro⟩, True.intro⟩, step127155⟩, step127156⟩, step127157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100718 : Forces 17 181 16 [1,3,8,0,0,13,14,6,15,9,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628631231882678c41862083102),(4,p 0x86185062c6b1431892278c41862083102),(12,p 0x86184e62c6b1431892278c41852082902),(8,p 0x430b66316318a1e58841842082102),(4,p 0x216d9318b1a2108),(2,p 0x85b318c162108)] ?_
  decide +kernel

theorem step127158 : Forces 17 181 17 [1,3,8,0,0,13,14,6,0,9,10,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127159 : Forces 17 181 17 [1,3,8,16,0,13,14,6,0,9,10,15,0,0,5,2] [] Required := by
  refine collision 1 4 5 7 27 ?_
  decide +kernel

theorem step154398 : Forces 17 181 18 [1,3,8,0,16,13,14,6,0,9,10,15,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154399 : Forces 17 181 18 [1,3,8,17,16,13,14,6,0,9,10,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154400 : Forces 17 181 18 [1,3,8,0,16,13,14,6,17,9,10,15,0,0,5,2] [] Required := by
  refine priced 282 [(8,p 0x86141ac20d58d6a878c41862083102),(12,p 0x86141ac1cd58d6a878c41852082902),(8,p 0x2184d6b058841842082102),(6,p 0x84d6b42108)] ?_
  decide +kernel

theorem step171707 : Forces 17 181 19 [1,3,8,0,16,13,14,6,0,9,10,15,17,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step171708 : Forces 17 181 19 [1,3,8,18,16,13,14,6,0,9,10,15,17,0,5,2] [] Required := by
  refine collision 2 5 10 13 42 ?_
  decide +kernel

theorem step171709 : Forces 17 181 19 [1,3,8,0,16,13,14,6,18,9,10,15,17,0,5,2] [] Required := by
  refine collision 5 9 9 13 51 ?_
  decide +kernel

theorem step171710 : Forces 17 181 19 [1,3,8,0,16,13,14,6,0,9,10,15,17,18,5,2] [] Required := by
  refine collision 10 12 13 16 25 ?_
  decide +kernel

theorem step154401 : Forces 17 181 18 [1,3,8,0,16,13,14,6,0,9,10,15,17,0,5,2] [] Required := by
  refine splitGap ?_ step171707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154402 : Forces 17 181 18 [1,3,8,0,16,13,14,6,0,9,10,15,0,17,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a42108)] ?_
  decide +kernel

theorem step127160 : Forces 17 181 17 [1,3,8,0,16,13,14,6,0,9,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step154398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154401⟩, step154402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127161 : Forces 17 181 17 [1,3,8,0,0,13,14,6,16,9,10,15,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step154403 : Forces 17 181 18 [1,3,8,0,0,13,14,6,0,9,10,15,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154404 : Forces 17 181 18 [1,3,8,17,0,13,14,6,0,9,10,15,16,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step154405 : Forces 17 181 18 [1,3,8,0,17,13,14,6,0,9,10,15,16,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step154406 : Forces 17 181 18 [1,3,8,0,0,13,14,6,17,9,10,15,16,0,5,2] [] Required := by
  refine collision 5 9 9 13 50 ?_
  decide +kernel

theorem step154407 : Forces 17 181 18 [1,3,8,0,0,13,14,6,0,9,10,15,16,17,5,2] [] Required := by
  refine collision 5 8 12 14 33 ?_
  decide +kernel

theorem step127162 : Forces 17 181 17 [1,3,8,0,0,13,14,6,0,9,10,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step154403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154404⟩, step154405⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127163 : Forces 17 181 17 [1,3,8,0,0,13,14,6,0,9,10,15,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step100719 : Forces 17 181 16 [1,3,8,0,0,13,14,6,0,9,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step127158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127159⟩, step127160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127162⟩, step127163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127164 : Forces 17 181 17 [1,3,8,0,0,13,14,6,0,9,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127165 : Forces 17 181 17 [1,3,8,16,0,13,14,6,0,9,10,0,15,0,5,2] [] Required := by
  refine collision 1 4 5 7 27 ?_
  decide +kernel

theorem step154408 : Forces 17 181 18 [1,3,8,0,16,13,14,6,0,9,10,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154409 : Forces 17 181 18 [1,3,8,17,16,13,14,6,0,9,10,0,15,0,5,2] [] Required := by
  refine collision 3 5 5 8 33 ?_
  decide +kernel

theorem step154410 : Forces 17 181 18 [1,3,8,0,16,13,14,6,17,9,10,0,15,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x850734d9ac58c62858a41842082102)] ?_
  decide +kernel

theorem step154411 : Forces 17 181 18 [1,3,8,0,16,13,14,6,0,9,10,17,15,0,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step154412 : Forces 17 181 18 [1,3,8,0,16,13,14,6,0,9,10,0,15,17,5,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step127166 : Forces 17 181 17 [1,3,8,0,16,13,14,6,0,9,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step154408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154410⟩, True.intro⟩, True.intro⟩, step154411⟩, True.intro⟩, step154412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127167 : Forces 17 181 17 [1,3,8,0,0,13,14,6,16,9,10,0,15,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8507350a0c58d628631231882678c41862083102),(104,p 0x2141cd366b16318a2268a41852082902),(729,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step154413 : Forces 17 181 18 [1,3,8,0,0,13,14,6,0,9,10,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154414 : Forces 17 181 18 [1,3,8,17,0,13,14,6,0,9,10,16,15,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x10a0e690730839641ca366a50312716931320a41051882884142),(667,p 0x42839a5ca4a04a4e3c52902946),(667,p 0x109ce69525281a2948)] ?_
  decide +kernel

theorem step154415 : Forces 17 181 18 [1,3,8,0,17,13,14,6,0,9,10,16,15,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step154416 : Forces 17 181 18 [1,3,8,0,0,13,14,6,17,9,10,16,15,0,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step154417 : Forces 17 181 18 [1,3,8,0,0,13,14,6,0,9,10,16,15,17,5,2] [] Required := by
  refine priced 1 [(1,p 0x2529162108)] ?_
  decide +kernel

theorem step127168 : Forces 17 181 17 [1,3,8,0,0,13,14,6,0,9,10,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step154413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154414⟩, step154415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154417⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127169 : Forces 17 181 17 [1,3,8,0,0,13,14,6,0,9,10,0,15,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x63182529162108)] ?_
  decide +kernel

theorem step100720 : Forces 17 181 16 [1,3,8,0,0,13,14,6,0,9,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step127164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127165⟩, step127166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127167⟩, True.intro⟩, True.intro⟩, step127168⟩, True.intro⟩, step127169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100721 : Forces 17 181 16 [1,3,8,0,0,13,14,6,0,9,10,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step80607 : Forces 17 181 15 [1,3,8,0,0,13,14,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100716⟩, step100717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100718⟩, True.intro⟩, True.intro⟩, step100719⟩, step100720⟩, step100721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80608 : Forces 17 181 15 [1,3,8,0,0,13,0,6,14,9,10,0,0,0,5,2] [] Required := by
  refine priced 99 [(6,p 0x86185062c6b14318918c41728e62678c41862083102),(2,p 0x2185b318b18c51320e61e58841842082102),(2,p 0x10c2d98c59120e61a58841842082102),(1,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step100722 : Forces 17 181 16 [1,3,8,0,0,13,0,6,0,9,10,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step100723 : Forces 17 181 16 [1,3,8,15,0,13,0,6,0,9,10,14,0,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x4309cd60d6ac6b545ca4a0990730f18a40a51852882942),(1,p 0x2174d6b0b94941120e61a2948)] ?_
  decide +kernel

theorem step127170 : Forces 17 181 17 [1,3,8,0,15,13,0,6,0,9,10,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(4,p 0x430a0d6106ac6b5464b4a0b94730839478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0a92730839478c41852082902),(8,p 0x10c26b585ca4a0990730739458841842082102),(4,p 0x84d6b452524473982108),(2,p 0x2135ad12948739c2108)] ?_
  decide +kernel

theorem step127171 : Forces 17 181 17 [1,3,8,16,15,13,0,6,0,9,10,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step154418 : Forces 17 181 18 [1,3,8,0,15,13,16,6,0,9,10,14,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154419 : Forces 17 181 18 [1,3,8,17,15,13,16,6,0,9,10,14,0,0,5,2] [] Required := by
  refine collision 0 4 5 7 29 ?_
  decide +kernel

theorem step154420 : Forces 17 181 18 [1,3,8,0,15,13,16,6,17,9,10,14,0,0,5,2] [] Required := by
  refine collision 4 8 8 12 50 ?_
  decide +kernel

theorem step154421 : Forces 17 181 18 [1,3,8,0,15,13,16,6,0,9,10,14,17,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step154422 : Forces 17 181 18 [1,3,8,0,15,13,16,6,0,9,10,14,0,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step127172 : Forces 17 181 17 [1,3,8,0,15,13,16,6,0,9,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step154418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154419⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154421⟩, step154422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127173 : Forces 17 181 17 [1,3,8,0,15,13,0,6,16,9,10,14,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x86141ac20d58d6a8b94730939478c41862083102)] ?_
  decide +kernel

theorem step127174 : Forces 17 181 17 [1,3,8,0,15,13,0,6,0,9,10,14,16,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6907307b9664c4a0b92730839468c41862083102),(834,p 0xe73839ce)] ?_
  decide +kernel

theorem step127175 : Forces 17 181 17 [1,3,8,0,15,13,0,6,0,9,10,14,0,16,5,2] [] Required := by
  refine priced 9998 [(238,p 0x10a0d6106ac6b5464c4a0b94730839468c41862083102),(238,p 0x10a0d60f6ac6b5464c4a0b92730839468c41862083102),(238,p 0x10a0d60e6ac6b5464c4a0a92730839468c41862083102),(1429,p 0x35ad12948839c2108)] ?_
  decide +kernel

theorem step100724 : Forces 17 181 16 [1,3,8,0,15,13,0,6,0,9,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step127170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127171⟩, True.intro⟩, True.intro⟩, step127172⟩, True.intro⟩, step127173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127174⟩, step127175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127176 : Forces 17 181 17 [1,3,8,0,0,13,15,6,0,9,10,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step127177 : Forces 17 181 17 [1,3,8,16,0,13,15,6,0,9,10,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step154423 : Forces 17 181 18 [1,3,8,0,16,13,15,6,0,9,10,14,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step154424 : Forces 17 181 18 [1,3,8,17,16,13,15,6,0,9,10,14,0,0,5,2] [] Required := by
  refine collision 3 5 9 12 33 ?_
  decide +kernel

theorem step154425 : Forces 17 181 18 [1,3,8,0,16,13,15,6,17,9,10,14,0,0,5,2] [] Required := by
  refine collision 4 8 8 12 50 ?_
  decide +kernel

theorem step154426 : Forces 17 181 18 [1,3,8,0,16,13,15,6,0,9,10,14,17,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step154427 : Forces 17 181 18 [1,3,8,0,16,13,15,6,0,9,10,14,0,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step127178 : Forces 17 181 17 [1,3,8,0,16,13,15,6,0,9,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step154423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154426⟩, step154427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127179 : Forces 17 181 17 [1,3,8,0,0,13,15,6,16,9,10,14,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa2678c41862083102),(4,p 0x218506b0835635aa2278c41862083102),(12,p 0x218506b0735635aa2278c41852082902),(8,p 0x86135ac1e58841842082102),(4,p 0x2135ad1a2108),(2,p 0x2135ad162108)] ?_
  decide +kernel

theorem step127180 : Forces 17 181 17 [1,3,8,0,0,13,15,6,0,9,10,14,16,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141cd20e61072c739464c4a05a4e29262278c41862083102)] ?_
  decide +kernel

theorem step127181 : Forces 17 181 17 [1,3,8,0,0,13,15,6,0,9,10,14,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step100725 : Forces 17 181 16 [1,3,8,0,0,13,15,6,0,9,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step127176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127177⟩, step127178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127180⟩, step127181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100726 : Forces 17 181 16 [1,3,8,0,0,13,0,6,15,9,10,14,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step100727 : Forces 17 181 16 [1,3,8,0,0,13,0,6,0,9,10,14,15,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141cd20e61072cc98941728e62278c41862083102),(555,p 0x850734b94941120e61a58841842082102),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step100728 : Forces 17 181 16 [1,3,8,0,0,13,0,6,0,9,10,14,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step80609 : Forces 17 181 15 [1,3,8,0,0,13,0,6,0,9,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step100722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100723⟩, step100724⟩, True.intro⟩, step100725⟩, True.intro⟩, step100726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100727⟩, step100728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100729 : Forces 17 181 16 [1,3,8,0,0,13,0,6,0,9,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step100730 : Forces 17 181 16 [1,3,8,15,0,13,0,6,0,9,10,0,14,0,5,2] [] Required := by
  refine priced 10002 [(652,p 0x42839a84e62c6b1464b4a0a92731118a40c51862883142),(73,p 0x42839a6cd62c63145cb4a0990730f18a40c51852882942),(471,p 0x850734d9ac58c628b94941320e61a2948),(36,p 0x42839a6cc62ca94941120e61a2948)] ?_
  decide +kernel

theorem step127182 : Forces 17 181 17 [1,3,8,0,15,13,0,6,0,9,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a0b94730939478c41862083102),(4,p 0x42839a85062c6b1464b4a0b94730839478c41862083102),(12,p 0x42839a84e62c6b1464b4a0a92730839478c41852082902),(8,p 0x42839a6cc62c63145ca4a0990730739458841842082102),(4,p 0x839c64c62c52524473982108),(2,p 0x839c318c12948739c2108)] ?_
  decide +kernel

theorem step127183 : Forces 17 181 17 [1,3,8,16,15,13,0,6,0,9,10,0,14,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step154428 : Forces 17 181 18 [1,3,8,0,15,13,16,6,0,9,10,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154429 : Forces 17 181 18 [1,3,8,17,15,13,16,6,0,9,10,0,14,0,5,2] [] Required := by
  refine collision 0 4 5 7 29 ?_
  decide +kernel

theorem step154430 : Forces 17 181 18 [1,3,8,0,15,13,16,6,17,9,10,0,14,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x850734d9ac58c62858a41842082102)] ?_
  decide +kernel

theorem step154431 : Forces 17 181 18 [1,3,8,0,15,13,16,6,0,9,10,17,14,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step154432 : Forces 17 181 18 [1,3,8,0,15,13,16,6,0,9,10,0,14,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step127184 : Forces 17 181 17 [1,3,8,0,15,13,16,6,0,9,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step154428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154430⟩, True.intro⟩, True.intro⟩, step154431⟩, True.intro⟩, step154432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127185 : Forces 17 181 17 [1,3,8,0,15,13,0,6,16,9,10,0,14,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd427b16358a18c48c620b94730839468c41862083102),(1,p 0x850734d98c58c628990730739458841842082102)] ?_
  decide +kernel

theorem step127186 : Forces 17 181 17 [1,3,8,0,15,13,0,6,0,9,10,16,14,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730739664b4a0a92730839468c41852082902)] ?_
  decide +kernel

theorem step127187 : Forces 17 181 17 [1,3,8,0,15,13,0,6,0,9,10,0,14,16,5,2] [] Required := by
  refine priced 5 [(1,p 0x366b16318a2e525044839858841842082102)] ?_
  decide +kernel

theorem step100731 : Forces 17 181 16 [1,3,8,0,15,13,0,6,0,9,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step127182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127183⟩, True.intro⟩, True.intro⟩, step127184⟩, True.intro⟩, step127185⟩, True.intro⟩, True.intro⟩, step127186⟩, True.intro⟩, step127187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127188 : Forces 17 181 17 [1,3,8,0,0,13,15,6,0,9,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step127189 : Forces 17 181 17 [1,3,8,16,0,13,15,6,0,9,10,0,14,0,5,2] [] Required := by
  refine collision 0 4 5 7 28 ?_
  decide +kernel

theorem step154433 : Forces 17 181 18 [1,3,8,0,16,13,15,6,0,9,10,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a3262502d2714930949478c41862083102),(4,p 0x10a0e6a1418b1ac5192d2816938a49878c41862083102),(12,p 0x10a0e6a1398b1ac5192d2814938949878c41852082902),(8,p 0x850734d98c58c628b94940949c58841842082102),(4,p 0x10738c98c58a4a42108),(2,p 0x41ce18c6094a42108)] ?_
  decide +kernel

theorem step154434 : Forces 17 181 18 [1,3,8,17,16,13,15,6,0,9,10,0,14,0,5,2] [] Required := by
  refine collision 1 4 5 7 28 ?_
  decide +kernel

theorem step154435 : Forces 17 181 18 [1,3,8,0,16,13,15,6,17,9,10,0,14,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x850734d9ac58c62858a41842082102)] ?_
  decide +kernel

theorem step154436 : Forces 17 181 18 [1,3,8,0,16,13,15,6,0,9,10,17,14,0,5,2] [] Required := by
  refine collision 4 8 9 13 50 ?_
  decide +kernel

theorem step171711 : Forces 17 181 19 [1,3,8,0,16,13,15,6,0,9,10,0,14,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x428316358a3262502d2714930949478c41862083102),(4,p 0x21418b1ac5192d2816938a49878c41862083102),(12,p 0x21398b1ac5192d2814938949878c41852082902),(8,p 0xd98c58c628b94940949c58841842082102),(4,p 0xc98c58a4a42108),(2,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step171712 : Forces 17 181 19 [1,3,8,18,16,13,15,6,0,9,10,0,14,17,5,2] [] Required := by
  refine collision 3 5 5 8 34 ?_
  decide +kernel

theorem step171713 : Forces 17 181 19 [1,3,8,0,16,13,15,6,18,9,10,0,14,17,5,2] [] Required := by
  refine collision 7 9 13 16 24 ?_
  decide +kernel

theorem step171714 : Forces 17 181 19 [1,3,8,0,16,13,15,6,0,9,10,18,14,17,5,2] [] Required := by
  refine collision 5 7 10 12 28 ?_
  decide +kernel

theorem step154437 : Forces 17 181 18 [1,3,8,0,16,13,15,6,0,9,10,0,14,17,5,2] [] Required := by
  refine splitGap ?_ step171711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171713⟩, True.intro⟩, True.intro⟩, step171714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127190 : Forces 17 181 17 [1,3,8,0,16,13,15,6,0,9,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step154433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154435⟩, True.intro⟩, True.intro⟩, step154436⟩, True.intro⟩, step154437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127191 : Forces 17 181 17 [1,3,8,0,0,13,15,6,16,9,10,0,14,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8507350a0c58d628631231882678c41862083102),(104,p 0x2141cd366b16318a2268a41852082902),(729,p 0x2141cd366b16318a1e58841842082102)] ?_
  decide +kernel

theorem step154438 : Forces 17 181 18 [1,3,8,0,0,13,15,6,0,9,10,16,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step154439 : Forces 17 181 18 [1,3,8,17,0,13,15,6,0,9,10,16,14,0,5,2] [] Required := by
  refine collision 1 4 5 7 28 ?_
  decide +kernel

theorem step154440 : Forces 17 181 18 [1,3,8,0,17,13,15,6,0,9,10,16,14,0,5,2] [] Required := by
  refine collision 4 6 11 13 30 ?_
  decide +kernel

theorem step154441 : Forces 17 181 18 [1,3,8,0,0,13,15,6,17,9,10,16,14,0,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step154442 : Forces 17 181 18 [1,3,8,0,0,13,15,6,0,9,10,16,14,17,5,2] [] Required := by
  refine priced 4 [(1,p 0x1529281a48841842082102)] ?_
  decide +kernel

theorem step127192 : Forces 17 181 17 [1,3,8,0,0,13,15,6,0,9,10,16,14,0,5,2] [] Required := by
  refine splitGap ?_ step154438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154439⟩, step154440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127193 : Forces 17 181 17 [1,3,8,0,0,13,15,6,0,9,10,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step100732 : Forces 17 181 16 [1,3,8,0,0,13,15,6,0,9,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step127188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127189⟩, step127190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step127191⟩, True.intro⟩, True.intro⟩, step127192⟩, True.intro⟩, step127193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100733 : Forces 17 181 16 [1,3,8,0,0,13,0,6,15,9,10,0,14,0,5,2] [] Required := by
  refine priced 98 [(6,p 0x42839a85062c6b14318918c41728e62678c41862083102),(1,p 0x10a0e69b358b18c51320e61a58841842082102),(3,p 0x850734d98c59320e61a58841842082102),(2,p 0xe738294a)] ?_
  decide +kernel

theorem step100734 : Forces 17 181 16 [1,3,8,0,0,13,0,6,0,9,10,15,14,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141cd20e61072cc98941728e62278c41862083102),(555,p 0x850734b94941120e61a58841842082102),(1111,p 0x739c294a)] ?_
  decide +kernel

theorem step100735 : Forces 17 181 16 [1,3,8,0,0,13,0,6,0,9,10,0,14,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step80610 : Forces 17 181 15 [1,3,8,0,0,13,0,6,0,9,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step100729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100730⟩, step100731⟩, True.intro⟩, step100732⟩, True.intro⟩, step100733⟩, True.intro⟩, True.intro⟩, step100734⟩, True.intro⟩, step100735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80611 : Forces 17 181 15 [1,3,8,0,0,13,0,6,0,9,10,0,0,14,5,2] [] Required := by
  refine collision 9 11 13 15 19 ?_
  decide +kernel

theorem step63990 : Forces 17 181 14 [1,3,8,0,0,13,0,6,0,9,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step80604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80605⟩, step80606⟩, True.intro⟩, step80607⟩, True.intro⟩, step80608⟩, True.intro⟩, True.intro⟩, step80609⟩, step80610⟩, step80611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63991 : Forces 17 181 14 [1,3,8,0,0,0,13,6,0,9,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step63992 : Forces 17 181 14 [1,3,8,0,0,0,0,6,13,9,10,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step63993 : Forces 17 181 14 [1,3,8,0,0,0,0,6,0,9,10,13,0,0,5,2] [] Required := by
  refine priced 9998 [(357,p 0x10c2835841ab1cd51931282eaa278c41862083102),(357,p 0x10c283583dab1ad51931282eaa278c41862083102),(715,p 0x3e6b5a2529226962108)] ?_
  decide +kernel

theorem step63994 : Forces 17 181 14 [1,3,8,0,0,0,0,6,0,9,10,0,13,0,5,2] [] Required := by
  refine priced 10003 [(313,p 0x10a0e6a1398b1ac5192d282a9a268a41852082902),(104,p 0x10a0e6a1398b1ac5172d282a8a268a41852082902),(521,p 0x10a0e69d358b1ac5172d282a8a268a41852082902),(312,p 0x10a0e69b358b18c51729282689e58841842082102),(313,p 0x1ce70c63079a294a)] ?_
  decide +kernel

theorem step63995 : Forces 17 181 14 [1,3,8,0,0,0,0,6,0,9,10,0,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631825291e6962108)] ?_
  decide +kernel

theorem step9040 : Forces 17 181 11 [1,3,8,0,0,0,0,6,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x218506b0d9ab5192d282a9a268c41852082902),(1,p 0x218506b0d9ab5192d282a9a268a41852082902),(1,p 0x2174d6b0c98b51525282289a48841842082102),(2,p 0x1ce70b5ac79a294a),(1,p 0x318c)] ?_
  decide +kernel

theorem step9041 : Forces 17 181 11 [1,3,8,0,0,0,0,6,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(57,p 0x2141cd42e9ab5192d282aaa268c41862083102),(57,p 0x2141cd42e9ab5192d282a9a268c41862083102),(57,p 0x2141cd42e9ab5192d282a9a268c41852082902),(515,p 0x2141cd42e9ab5172d282a9a268a41852082902),(57,p 0x2141cd42d9ab5172d282a9a268a41852082902),(228,p 0x2141cd3ad9ab5172d282a9a268a41852082902),(172,p 0x2141cd36d98b51729282689a58841842082102),(343,p 0xb5ac79a294a)] ?_
  decide +kernel

theorem step9042 : Forces 17 181 11 [1,3,8,0,0,0,0,6,0,9,0,0,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad625291e6962108)] ?_
  decide +kernel

theorem step9043 : Forces 17 181 11 [1,3,8,0,0,0,0,6,0,0,9,0,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430c283166d931282eaa678c41862083102),(4,p 0x430c283166d92d282eaa278c41862083102),(12,p 0x430c273166d92d282a9a278c41852082902),(8,p 0x430b6631665729282689e58841842082102),(4,p 0x10b6c98c59729292279a2108),(2,p 0x42d98c61525291e6962108)] ?_
  decide +kernel

theorem step9044 : Forces 17 181 11 [1,3,8,10,0,0,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(18,p 0x21861418b3ad98941755320a41051872883942),(114,p 0x21861418b36d9894175531ca40e51872883942),(18,p 0x21861418b36c9894175531ca40e51872883942),(246,p 0x21861398b36c96941555118a40c51862883142),(13,p 0x21861398b36c9694154d118a40c51852882942),(42,p 0x2185d358b32b96941344f18a40a51852882942),(464,p 0x86174d62ccae52504d13c52902946),(41,p 0x8616cd62ccae52504d13c52902946),(5,p 0x85d6cc62ccaa4a5044f3452902946),(36,p 0x85b6cc62ccaa4a5044f3452902946),(5,p 0x85b6cc62cbaa4a5044f3452902946),(39,p 0x85b64c62cbaa4a5044f3452902946),(4,p 0x10b6c98c5975494a089e314a),(41,p 0x10b6c98c5975494a089e294a),(91,p 0x42db263165c94a489a294a),(5,p 0x42db263165494a489a294a),(986,p 0xeb663185494a479a294a),(135,p 0x39ce18c61525291e318c)] ?_
  decide +kernel

theorem step9045 : Forces 17 181 11 [1,3,8,0,10,0,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 9996 [(377,p 0x21861418b36c9894174c931478c41862083102),(189,p 0x2185d358b32b96941544831468a41852082902),(189,p 0x2185d358b32b96941344831468a41852082902),(188,p 0x2185d358b32b96941344831458a41852082902),(189,p 0x216d9318b2e99294113463142108),(566,p 0x3ad98c61525291e318c),(377,p 0xeb66318294a1e318c)] ?_
  decide +kernel

theorem step63996 : Forces 17 181 14 [1,3,8,0,0,10,0,6,0,0,9,0,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x21861418b36c98941728e62678c41862083102),(4,p 0x21861418b36c96941728e62278c41862083102),(12,p 0x21861398b36c96941524e62278c41852082902),(8,p 0x2185b318b32b94941320e61e58841842082102),(4,p 0x85b64c62cb9494911ce61a2108),(2,p 0x85b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step63997 : Forces 17 181 14 [1,3,8,13,0,10,0,6,0,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x10c30a0c59b64c4a0b9473131ca40c51862883142),(334,p 0x10c2d9ac5995cb4a0990730d18a40a51852882942),(1000,p 0x2175b318b2ea92941120e61a2948)] ?_
  decide +kernel

end Pure17L181
