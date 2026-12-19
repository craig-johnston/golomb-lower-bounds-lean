import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82121 : Forces 17 181 15 [1,3,8,0,13,0,10,0,0,6,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e54931478c41862083102),(4,p 0x10c2835884d5a8cae5a0e54831478c41862083102),(12,p 0x10c2835874d5a8cae520e4c831478c41852082902),(8,p 0x10c26b5864c5a8baa4a0e44731458841842082102),(4,p 0x426b5a64b5a8aa2420e3c63142108),(2,p 0x109ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step82122 : Forces 17 181 15 [1,3,8,14,13,0,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x86141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x218506b0e9ab5195ca41c99062873103186),(8,p 0x86135ac3262d45d5250722398a),(4,p 0x2135ad325ad455121071e318a),(2,p 0x84d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step102767 : Forces 17 181 16 [1,3,8,0,13,14,10,0,0,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step102768 : Forces 17 181 16 [1,3,8,15,13,14,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step129939 : Forces 17 181 17 [1,3,8,0,13,14,10,15,0,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129940 : Forces 17 181 17 [1,3,8,16,13,14,10,15,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129941 : Forces 17 181 17 [1,3,8,0,13,14,10,15,16,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step129942 : Forces 17 181 17 [1,3,8,0,13,14,10,15,0,6,16,9,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step129943 : Forces 17 181 17 [1,3,8,0,13,14,10,15,0,6,0,9,16,0,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step156510 : Forces 17 181 18 [1,3,8,0,13,14,10,15,0,6,0,9,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156511 : Forces 17 181 18 [1,3,8,17,13,14,10,15,0,6,0,9,0,16,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156512 : Forces 17 181 18 [1,3,8,0,13,14,10,15,17,6,0,9,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step156513 : Forces 17 181 18 [1,3,8,0,13,14,10,15,0,6,17,9,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156514 : Forces 17 181 18 [1,3,8,0,13,14,10,15,0,6,0,9,17,16,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8c94940a49c68a41852082902),(1,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step129944 : Forces 17 181 17 [1,3,8,0,13,14,10,15,0,6,0,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step156510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156512⟩, True.intro⟩, step156513⟩, True.intro⟩, step156514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102769 : Forces 17 181 16 [1,3,8,0,13,14,10,15,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129941⟩, True.intro⟩, step129942⟩, True.intro⟩, step129943⟩, step129944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129945 : Forces 17 181 17 [1,3,8,0,13,14,10,0,15,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129946 : Forces 17 181 17 [1,3,8,16,13,14,10,0,15,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step129947 : Forces 17 181 17 [1,3,8,0,13,14,10,16,15,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step129948 : Forces 17 181 17 [1,3,8,0,13,14,10,0,15,6,16,9,0,0,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step129949 : Forces 17 181 17 [1,3,8,0,13,14,10,0,15,6,0,9,16,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(370,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902)] ?_
  decide +kernel

theorem step129950 : Forces 17 181 17 [1,3,8,0,13,14,10,0,15,6,0,9,0,16,5,2] [] Required := by
  refine collision 8 10 13 15 21 ?_
  decide +kernel

theorem step102770 : Forces 17 181 16 [1,3,8,0,13,14,10,0,15,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129947⟩, True.intro⟩, True.intro⟩, step129948⟩, True.intro⟩, step129949⟩, step129950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102771 : Forces 17 181 16 [1,3,8,0,13,14,10,0,0,6,15,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step102772 : Forces 17 181 16 [1,3,8,0,13,14,10,0,0,6,0,9,15,0,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step129951 : Forces 17 181 17 [1,3,8,0,13,14,10,0,0,6,0,9,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step129952 : Forces 17 181 17 [1,3,8,16,13,14,10,0,0,6,0,9,0,15,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step156515 : Forces 17 181 18 [1,3,8,0,13,14,10,16,0,6,0,9,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156516 : Forces 17 181 18 [1,3,8,17,13,14,10,16,0,6,0,9,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step172322 : Forces 17 181 19 [1,3,8,0,13,14,10,16,17,6,0,9,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172323 : Forces 17 181 19 [1,3,8,18,13,14,10,16,17,6,0,9,0,15,5,2] [] Required := by
  refine collision 2 5 7 10 39 ?_
  decide +kernel

theorem step172324 : Forces 17 181 19 [1,3,8,0,13,14,10,16,17,6,18,9,0,15,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step172325 : Forces 17 181 19 [1,3,8,0,13,14,10,16,17,6,0,9,18,15,5,2] [] Required := by
  refine collision 5 8 12 16 40 ?_
  decide +kernel

theorem step156517 : Forces 17 181 18 [1,3,8,0,13,14,10,16,17,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step172322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172324⟩, True.intro⟩, step172325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156518 : Forces 17 181 18 [1,3,8,0,13,14,10,16,0,6,17,9,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step156519 : Forces 17 181 18 [1,3,8,0,13,14,10,16,0,6,0,9,17,15,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step129953 : Forces 17 181 17 [1,3,8,0,13,14,10,16,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step156515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156517⟩, True.intro⟩, step156518⟩, True.intro⟩, step156519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129954 : Forces 17 181 17 [1,3,8,0,13,14,10,0,16,6,0,9,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step129955 : Forces 17 181 17 [1,3,8,0,13,14,10,0,0,6,16,9,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step129956 : Forces 17 181 17 [1,3,8,0,13,14,10,0,0,6,0,9,16,15,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x366ad4655290710830841468a41852082902),(526,p 0xc96b51544841c2108),(526,p 0x264210)] ?_
  decide +kernel

theorem step102773 : Forces 17 181 16 [1,3,8,0,13,14,10,0,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step129951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129953⟩, step129954⟩, True.intro⟩, step129955⟩, True.intro⟩, step129956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82123 : Forces 17 181 15 [1,3,8,0,13,14,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102769⟩, step102770⟩, True.intro⟩, step102771⟩, True.intro⟩, step102772⟩, step102773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102774 : Forces 17 181 16 [1,3,8,0,13,0,10,14,0,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step102775 : Forces 17 181 16 [1,3,8,15,13,0,10,14,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d272a498a1cc40c61863083182),(4,p 0x430a0d621356a325a502d272a418a1cc40c61863083182),(12,p 0x10c2835874d5a8c96940a49c99062873103186),(8,p 0x4309ad619316a2e5250252722398a),(4,p 0x2135ad325ad429291e318a),(2,p 0x2135ad16b5894a4318c)] ?_
  decide +kernel

theorem step129957 : Forces 17 181 17 [1,3,8,0,13,15,10,14,0,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129958 : Forces 17 181 17 [1,3,8,16,13,15,10,14,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step129959 : Forces 17 181 17 [1,3,8,0,13,15,10,14,16,6,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129960 : Forces 17 181 17 [1,3,8,0,13,15,10,14,0,6,16,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step129961 : Forces 17 181 17 [1,3,8,0,13,15,10,14,0,6,0,9,16,0,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step156520 : Forces 17 181 18 [1,3,8,0,13,15,10,14,0,6,0,9,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156521 : Forces 17 181 18 [1,3,8,17,13,15,10,14,0,6,0,9,0,16,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156522 : Forces 17 181 18 [1,3,8,0,13,15,10,14,17,6,0,9,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step156523 : Forces 17 181 18 [1,3,8,0,13,15,10,14,0,6,17,9,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156524 : Forces 17 181 18 [1,3,8,0,13,15,10,14,0,6,0,9,17,16,5,2] [] Required := by
  refine collision 4 7 12 15 38 ?_
  decide +kernel

theorem step129962 : Forces 17 181 17 [1,3,8,0,13,15,10,14,0,6,0,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step156520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156522⟩, True.intro⟩, step156523⟩, True.intro⟩, step156524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102776 : Forces 17 181 16 [1,3,8,0,13,15,10,14,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129959⟩, True.intro⟩, step129960⟩, True.intro⟩, step129961⟩, step129962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102777 : Forces 17 181 16 [1,3,8,0,13,0,10,14,15,6,0,9,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102778 : Forces 17 181 16 [1,3,8,0,13,0,10,14,0,6,15,9,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step102779 : Forces 17 181 16 [1,3,8,0,13,0,10,14,0,6,0,9,15,0,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step102780 : Forces 17 181 16 [1,3,8,0,13,0,10,14,0,6,0,9,0,15,5,2] [] Required := by
  refine priced 10004 [(313,p 0x2141ac366ad464b4a0524e4c831468a41852082902),(625,p 0x2141ac366ad464b4a0524e44831468a41852082902),(312,p 0xd9ad619316a2a4a503c631458841842082102),(313,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step82124 : Forces 17 181 15 [1,3,8,0,13,0,10,14,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102775⟩, True.intro⟩, step102776⟩, True.intro⟩, True.intro⟩, step102777⟩, True.intro⟩, step102778⟩, True.intro⟩, step102779⟩, step102780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102781 : Forces 17 181 16 [1,3,8,0,13,0,10,0,14,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step102782 : Forces 17 181 16 [1,3,8,15,13,0,10,0,14,6,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d072a498a1cc40c61863083182),(4,p 0x430a0d621356a18b4972d072a418a1cc40c61863083182),(12,p 0x10c2835874d5a862d25ca41c99062873103186),(8,p 0x4309ad619316a16b495250722398a),(4,p 0x84d6b4c96b51121071e318a),(2,p 0x2135ad16b588420318c)] ?_
  decide +kernel

theorem step129963 : Forces 17 181 17 [1,3,8,0,13,15,10,0,14,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129964 : Forces 17 181 17 [1,3,8,16,13,15,10,0,14,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step129965 : Forces 17 181 17 [1,3,8,0,13,15,10,16,14,6,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129966 : Forces 17 181 17 [1,3,8,0,13,15,10,0,14,6,16,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step129967 : Forces 17 181 17 [1,3,8,0,13,15,10,0,14,6,0,9,16,0,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step156525 : Forces 17 181 18 [1,3,8,0,13,15,10,0,14,6,0,9,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step156526 : Forces 17 181 18 [1,3,8,17,13,15,10,0,14,6,0,9,0,16,5,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step156527 : Forces 17 181 18 [1,3,8,0,13,15,10,17,14,6,0,9,0,16,5,2] [] Required := by
  refine priced 40 [(1,p 0x10a0d61b356a18b48b5a078c41862083102),(3,p 0x10a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step156528 : Forces 17 181 18 [1,3,8,0,13,15,10,0,14,6,17,9,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step156529 : Forces 17 181 18 [1,3,8,0,13,15,10,0,14,6,0,9,17,16,5,2] [] Required := by
  refine collision 4 7 12 15 38 ?_
  decide +kernel

theorem step129968 : Forces 17 181 17 [1,3,8,0,13,15,10,0,14,6,0,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step156525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156527⟩, True.intro⟩, True.intro⟩, step156528⟩, True.intro⟩, step156529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102783 : Forces 17 181 16 [1,3,8,0,13,15,10,0,14,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129965⟩, True.intro⟩, True.intro⟩, step129966⟩, True.intro⟩, step129967⟩, step129968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102784 : Forces 17 181 16 [1,3,8,0,13,0,10,15,14,6,0,9,0,0,5,2] [] Required := by
  refine priced 10007 [(137,p 0x430a0d621416a1ab48c5a062ce5ca31488e41872083902),(682,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(171,p 0x10c26b5864c5a85ad244731468a41852082902),(785,p 0xe738318c)] ?_
  decide +kernel

theorem step102785 : Forces 17 181 16 [1,3,8,0,13,0,10,0,14,6,15,9,0,0,5,2] [] Required := by
  refine priced 9999 [(117,p 0x430a0d6106ac835435a932620e5ca31478e41872083902),(217,p 0x430a0d6106ac835435a932620e54931478e41872083902),(201,p 0x218506b06b5635aa2e520e4c831468a41852082902),(268,p 0x10c2735835ab2a520e44731468a41852082902),(434,p 0x84d6b489083873182108)] ?_
  decide +kernel

theorem step102786 : Forces 17 181 16 [1,3,8,0,13,0,10,0,14,6,0,9,15,0,5,2] [] Required := by
  refine priced 10001 [(103,p 0x42839a41cc4282d43569325a0e54a31478e41872083902),(619,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(309,p 0x42839a41cc366ad431692a520e44731468a41852082902),(103,p 0x39ce16b588420318c)] ?_
  decide +kernel

theorem step102787 : Forces 17 181 16 [1,3,8,0,13,0,10,0,14,6,0,9,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step82125 : Forces 17 181 15 [1,3,8,0,13,0,10,0,14,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102782⟩, True.intro⟩, step102783⟩, True.intro⟩, step102784⟩, True.intro⟩, True.intro⟩, step102785⟩, True.intro⟩, step102786⟩, step102787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82126 : Forces 17 181 15 [1,3,8,0,13,0,10,0,0,6,14,9,0,0,5,2] [] Required := by
  refine priced 10003 [(67,p 0x86141ac20d5906a8db2620e5ca31488e41872083902),(333,p 0x86141ac20d5906a8db2620e54931488e41872083902),(267,p 0x86141ac1ad58d6a8cae520e44831468a41852082902),(266,p 0x84d6b4aa2420e1cc6122106),(267,p 0x2135ad2a89083863182108)] ?_
  decide +kernel

theorem step82127 : Forces 17 181 15 [1,3,8,0,13,0,10,0,0,6,0,9,14,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x85073483988505a8db25a0e54a31478e41872083902),(1,p 0x85073483986cd5a8cae520e4c831468a41852082902),(1,p 0x85073483986cd5a8baa520e44831468a41852082902),(1,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step102788 : Forces 17 181 16 [1,3,8,0,13,0,10,0,0,6,0,9,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e54931478c41862083102),(4,p 0x42835884d5a8cae5a0e54831478c41862083102),(12,p 0x42835874d5a8cae520e4c831478c41852082902),(8,p 0x426b5864c5a8baa4a0e44731458841842082102),(4,p 0x6b5a64b5a8aa2420e3c63142108),(2,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step102789 : Forces 17 181 16 [1,3,8,15,13,0,10,0,0,6,0,9,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x2141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x8506b0e9ab5195ca41c99062873103186),(8,p 0x2135ac3262d45d5250722398a),(4,p 0x35ad325ad455121071e318a),(2,p 0xd6b45ad64c8420318c)] ?_
  decide +kernel

theorem step129969 : Forces 17 181 17 [1,3,8,0,13,15,10,0,0,6,0,9,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step129970 : Forces 17 181 17 [1,3,8,16,13,15,10,0,0,6,0,9,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step156530 : Forces 17 181 18 [1,3,8,0,13,15,10,16,0,6,0,9,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156531 : Forces 17 181 18 [1,3,8,17,13,15,10,16,0,6,0,9,0,14,5,2] [] Required := by
  refine collision 1 5 5 8 41 ?_
  decide +kernel

theorem step172326 : Forces 17 181 19 [1,3,8,0,13,15,10,16,17,6,0,9,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b40b59c78c41862083102),(4,p 0x2141ac426ad4316916b40b59c78c41862083102),(12,p 0x10a0d61d356a18b48b5a078c41852082902),(8,p 0x84d6b0c98b50b5a458841842082102),(4,p 0x6b5a64b5a82108),(2,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step172327 : Forces 17 181 19 [1,3,8,18,13,15,10,16,17,6,0,9,0,14,5,2] [] Required := by
  refine collision 2 5 7 10 39 ?_
  decide +kernel

theorem step172328 : Forces 17 181 19 [1,3,8,0,13,15,10,16,17,6,18,9,0,14,5,2] [] Required := by
  refine collision 7 9 9 12 33 ?_
  decide +kernel

theorem step172329 : Forces 17 181 19 [1,3,8,0,13,15,10,16,17,6,0,9,18,14,5,2] [] Required := by
  refine collision 7 10 12 16 39 ?_
  decide +kernel

theorem step156532 : Forces 17 181 18 [1,3,8,0,13,15,10,16,17,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step172326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172328⟩, True.intro⟩, step172329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156533 : Forces 17 181 18 [1,3,8,0,13,15,10,16,0,6,17,9,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step156534 : Forces 17 181 18 [1,3,8,0,13,15,10,16,0,6,0,9,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step129971 : Forces 17 181 17 [1,3,8,0,13,15,10,16,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step156530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156532⟩, True.intro⟩, step156533⟩, True.intro⟩, step156534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129972 : Forces 17 181 17 [1,3,8,0,13,15,10,0,16,6,0,9,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0d98b50c5a4a94838841868a41852082902),(2,p 0xd6b4b96b5084202108)] ?_
  decide +kernel

theorem step129973 : Forces 17 181 17 [1,3,8,0,13,15,10,0,0,6,16,9,0,14,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step129974 : Forces 17 181 17 [1,3,8,0,13,15,10,0,0,6,0,9,16,14,5,2] [] Required := by
  refine collision 5 7 11 13 25 ?_
  decide +kernel

theorem step102790 : Forces 17 181 16 [1,3,8,0,13,15,10,0,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step129969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129971⟩, step129972⟩, True.intro⟩, step129973⟩, True.intro⟩, step129974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102791 : Forces 17 181 16 [1,3,8,0,13,0,10,15,0,6,0,9,0,14,5,2] [] Required := by
  refine priced 10004 [(732,p 0x2141ac366ad464b4a0524e44831468a41852082902),(244,p 0x2141ac3662d464a4a0524e44731468a41852082902),(244,p 0xd9ad619316a2a4a503c631458841842082102),(731,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step102792 : Forces 17 181 16 [1,3,8,0,13,0,10,0,15,6,0,9,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step102793 : Forces 17 181 16 [1,3,8,0,13,0,10,0,0,6,15,9,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step102794 : Forces 17 181 16 [1,3,8,0,13,0,10,0,0,6,0,9,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8caa520e44731468a41852082902),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step82128 : Forces 17 181 15 [1,3,8,0,13,0,10,0,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step102788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102789⟩, True.intro⟩, step102790⟩, True.intro⟩, step102791⟩, step102792⟩, True.intro⟩, step102793⟩, True.intro⟩, step102794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65661 : Forces 17 181 14 [1,3,8,0,13,0,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step82121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82122⟩, True.intro⟩, step82123⟩, True.intro⟩, step82124⟩, step82125⟩, True.intro⟩, step82126⟩, True.intro⟩, step82127⟩, step82128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82129 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,6,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step82130 : Forces 17 181 15 [1,3,8,14,0,13,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step102795 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step102796 : Forces 17 181 16 [1,3,8,15,14,13,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step129975 : Forces 17 181 17 [1,3,8,0,14,13,10,15,0,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129976 : Forces 17 181 17 [1,3,8,16,14,13,10,15,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 5 5 8 38 ?_
  decide +kernel

theorem step129977 : Forces 17 181 17 [1,3,8,0,14,13,10,15,16,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step129978 : Forces 17 181 17 [1,3,8,0,14,13,10,15,0,6,16,9,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step129979 : Forces 17 181 17 [1,3,8,0,14,13,10,15,0,6,0,9,16,0,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step129980 : Forces 17 181 17 [1,3,8,0,14,13,10,15,0,6,0,9,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102797 : Forces 17 181 16 [1,3,8,0,14,13,10,15,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129977⟩, True.intro⟩, step129978⟩, True.intro⟩, step129979⟩, step129980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129981 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step129982 : Forces 17 181 17 [1,3,8,16,14,13,10,0,15,6,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step129983 : Forces 17 181 17 [1,3,8,0,14,13,10,16,15,6,0,9,0,0,5,2] [] Required := by
  refine collision 4 7 7 10 37 ?_
  decide +kernel

theorem step129984 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,6,16,9,0,0,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step129985 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,6,0,9,16,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(370,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902)] ?_
  decide +kernel

theorem step129986 : Forces 17 181 17 [1,3,8,0,14,13,10,0,15,6,0,9,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102798 : Forces 17 181 16 [1,3,8,0,14,13,10,0,15,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129983⟩, True.intro⟩, True.intro⟩, step129984⟩, True.intro⟩, step129985⟩, step129986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102799 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,6,15,9,0,0,5,2] [] Required := by
  refine priced 10001 [(222,p 0x430a0d6106ac83546d9310716830a41488e41872083902),(253,p 0x430a0d6106ac83546d92d0714830941478e41872083902),(126,p 0x430a0d60e6ac6b54657290710830841478c41862083102),(538,p 0x109ad69544841c2108)] ?_
  decide +kernel

theorem step102800 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,6,0,9,15,0,5,2] [] Required := by
  refine priced 9997 [(177,p 0x42839a41cc4282d46d92d0714830941478e41872083902),(531,p 0x42839a41cc366ad4657290712830841468a41852082902),(265,p 0x2141cd20e61b356a2ea94838841868a41852082902),(177,p 0x739c2d6b264210)] ?_
  decide +kernel

theorem step129987 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,6,0,9,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step129988 : Forces 17 181 17 [1,3,8,16,14,13,10,0,0,6,0,9,0,15,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step156535 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,6,0,9,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156536 : Forces 17 181 18 [1,3,8,17,14,13,10,16,0,6,0,9,0,15,5,2] [] Required := by
  refine collision 2 5 5 8 39 ?_
  decide +kernel

theorem step156537 : Forces 17 181 18 [1,3,8,0,14,13,10,16,17,6,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156538 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,6,17,9,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step156539 : Forces 17 181 18 [1,3,8,0,14,13,10,16,0,6,0,9,17,15,5,2] [] Required := by
  refine collision 5 8 12 16 39 ?_
  decide +kernel

theorem step129989 : Forces 17 181 17 [1,3,8,0,14,13,10,16,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step156535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156537⟩, True.intro⟩, step156538⟩, True.intro⟩, step156539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129990 : Forces 17 181 17 [1,3,8,0,14,13,10,0,16,6,0,9,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step129991 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,6,16,9,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step129992 : Forces 17 181 17 [1,3,8,0,14,13,10,0,0,6,0,9,16,15,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x366ad4655290710830841468a41852082902),(526,p 0xc96b51544841c2108),(526,p 0x264210)] ?_
  decide +kernel

theorem step102801 : Forces 17 181 16 [1,3,8,0,14,13,10,0,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step129987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129989⟩, step129990⟩, True.intro⟩, step129991⟩, True.intro⟩, step129992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82131 : Forces 17 181 15 [1,3,8,0,14,13,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102797⟩, step102798⟩, True.intro⟩, step102799⟩, True.intro⟩, step102800⟩, step102801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102802 : Forces 17 181 16 [1,3,8,0,0,13,10,14,0,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step102803 : Forces 17 181 16 [1,3,8,15,0,13,10,14,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step129993 : Forces 17 181 17 [1,3,8,0,15,13,10,14,0,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step129994 : Forces 17 181 17 [1,3,8,16,15,13,10,14,0,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step129995 : Forces 17 181 17 [1,3,8,0,15,13,10,14,16,6,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step129996 : Forces 17 181 17 [1,3,8,0,15,13,10,14,0,6,16,9,0,0,5,2] [] Required := by
  refine priced 10002 [(192,p 0x218506b0835641aa366250312716930a49489041872083902),(193,p 0x218506b0835641aa366250312716930a49488e41872083902),(192,p 0x218506b0835641aa366250312714930949488e41872083902)] ?_
  decide +kernel

theorem step129997 : Forces 17 181 17 [1,3,8,0,15,13,10,14,0,6,0,9,16,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x10a0e690730d9ab5192d2814938949868a41852082902),(370,p 0x85073483986cd5a8b94940a49c68a41852082902)] ?_
  decide +kernel

theorem step129998 : Forces 17 181 17 [1,3,8,0,15,13,10,14,0,6,0,9,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102804 : Forces 17 181 16 [1,3,8,0,15,13,10,14,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step129993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129995⟩, True.intro⟩, step129996⟩, True.intro⟩, step129997⟩, step129998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102805 : Forces 17 181 16 [1,3,8,0,0,13,10,14,15,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d22d682268c41852082902),(477,p 0x109ad6992d6a162108)] ?_
  decide +kernel

theorem step102806 : Forces 17 181 16 [1,3,8,0,0,13,10,14,0,6,15,9,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step102807 : Forces 17 181 16 [1,3,8,0,0,13,10,14,0,6,0,9,15,0,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step129999 : Forces 17 181 17 [1,3,8,0,0,13,10,14,0,6,0,9,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130000 : Forces 17 181 17 [1,3,8,16,0,13,10,14,0,6,0,9,0,15,5,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step156540 : Forces 17 181 18 [1,3,8,0,16,13,10,14,0,6,0,9,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156541 : Forces 17 181 18 [1,3,8,17,16,13,10,14,0,6,0,9,0,15,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step156542 : Forces 17 181 18 [1,3,8,0,16,13,10,14,17,6,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156543 : Forces 17 181 18 [1,3,8,0,16,13,10,14,0,6,17,9,0,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step156544 : Forces 17 181 18 [1,3,8,0,16,13,10,14,0,6,0,9,17,15,5,2] [] Required := by
  refine collision 4 7 12 16 39 ?_
  decide +kernel

theorem step130001 : Forces 17 181 17 [1,3,8,0,16,13,10,14,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step156540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156542⟩, True.intro⟩, step156543⟩, True.intro⟩, step156544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130002 : Forces 17 181 17 [1,3,8,0,0,13,10,14,16,6,0,9,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step130003 : Forces 17 181 17 [1,3,8,0,0,13,10,14,0,6,16,9,0,15,5,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step130004 : Forces 17 181 17 [1,3,8,0,0,13,10,14,0,6,0,9,16,15,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b316a2e525025271e58a41842082102)] ?_
  decide +kernel

theorem step102808 : Forces 17 181 16 [1,3,8,0,0,13,10,14,0,6,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step129999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130000⟩, step130001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130002⟩, True.intro⟩, step130003⟩, True.intro⟩, step130004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82132 : Forces 17 181 15 [1,3,8,0,0,13,10,14,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102803⟩, step102804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102805⟩, True.intro⟩, step102806⟩, True.intro⟩, step102807⟩, step102808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102809 : Forces 17 181 16 [1,3,8,0,0,13,10,0,14,6,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step102810 : Forces 17 181 16 [1,3,8,15,0,13,10,0,14,6,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step130005 : Forces 17 181 17 [1,3,8,0,15,13,10,0,14,6,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step130006 : Forces 17 181 17 [1,3,8,16,15,13,10,0,14,6,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step130007 : Forces 17 181 17 [1,3,8,0,15,13,10,16,14,6,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(213,p 0x10c283588505a86ad2316818b38b59888e41872083902),(159,p 0x430a0d61b356a18b48b5a078c41862083102),(479,p 0x430a0d61b356a18b48b5a068a41852082902)] ?_
  decide +kernel

theorem step130008 : Forces 17 181 17 [1,3,8,0,15,13,10,0,14,6,16,9,0,0,5,2] [] Required := by
  refine priced 10004 [(116,p 0x218506b0835641aa1ad499310716830a41488e41872083902),(347,p 0x218506b0835641aa1ad499310714830a41478e41872083902),(116,p 0x218506b0835639aa1ad499310714830a41478e41872083902),(39,p 0x10c2835835ab1ad5192d0714830841478e41872083902)] ?_
  decide +kernel

theorem step130009 : Forces 17 181 17 [1,3,8,0,15,13,10,0,14,6,0,9,16,0,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141cd20e61b356a18b497290712830841468a41852082902),(370,p 0x10a0e690730d9ab50c5a4a94838841868a41852082902)] ?_
  decide +kernel

theorem step130010 : Forces 17 181 17 [1,3,8,0,15,13,10,0,14,6,0,9,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step102811 : Forces 17 181 16 [1,3,8,0,15,13,10,0,14,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step130005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130007⟩, True.intro⟩, True.intro⟩, step130008⟩, True.intro⟩, step130009⟩, step130010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102812 : Forces 17 181 16 [1,3,8,0,0,13,10,15,14,6,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10c283586cd5a862d22d682268c41852082902),(477,p 0x109ad6992d6a162108)] ?_
  decide +kernel

theorem step102813 : Forces 17 181 16 [1,3,8,0,0,13,10,0,14,6,15,9,0,0,5,2] [] Required := by
  refine priced 10003 [(494,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(247,p 0x42d9ad61321071a48841842082102),(617,p 0x426b5a2108162108)] ?_
  decide +kernel

theorem step102814 : Forces 17 181 16 [1,3,8,0,0,13,10,0,14,6,0,9,15,0,5,2] [] Required := by
  refine priced 10002 [(64,p 0x42839a41cc4282d4356936620e2d062a78e41872083902),(609,p 0x42839a41cc366ad431692e520e25062268a41852082902),(385,p 0x42839a41cc366ad431692a520e21061e68a41852082902),(32,p 0x10738c96b51121071a2108)] ?_
  decide +kernel

theorem step102815 : Forces 17 181 16 [1,3,8,0,0,13,10,0,14,6,0,9,0,15,5,2] [] Required := by
  refine collision 8 10 13 15 20 ?_
  decide +kernel

theorem step82133 : Forces 17 181 15 [1,3,8,0,0,13,10,0,14,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102810⟩, step102811⟩, True.intro⟩, True.intro⟩, step102812⟩, True.intro⟩, True.intro⟩, step102813⟩, True.intro⟩, step102814⟩, step102815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82134 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,6,14,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step82135 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,6,0,9,14,0,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step102816 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,6,0,9,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e29062678c41862083102),(4,p 0x42835884d5a8cae5a0e29062278c41862083102),(12,p 0x42835874d5a8cae520e25062278c41852082902),(8,p 0x426b5864c5a8baa4a0e21061e58841842082102),(4,p 0x35ad325ad455121071a2108),(2,p 0x35ad16b5932108162108)] ?_
  decide +kernel

theorem step102817 : Forces 17 181 16 [1,3,8,15,0,13,10,0,0,6,0,9,0,14,5,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step130011 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,6,0,9,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d0714830941478c41862083102),(4,p 0x2141ac426ad46572d0714830841478c41862083102),(12,p 0x2141ac3a6ad4657290712830841478c41852082902),(8,p 0x109ad619316a2ea92838841858841842082102),(4,p 0xd6b4c96b51544841c2108),(2,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step130012 : Forces 17 181 17 [1,3,8,16,15,13,10,0,0,6,0,9,0,14,5,2] [] Required := by
  refine collision 0 4 4 6 28 ?_
  decide +kernel

theorem step156545 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,6,0,9,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156546 : Forces 17 181 18 [1,3,8,17,15,13,10,16,0,6,0,9,0,14,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step156547 : Forces 17 181 18 [1,3,8,0,15,13,10,16,17,6,0,9,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156548 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,6,17,9,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step156549 : Forces 17 181 18 [1,3,8,0,15,13,10,16,0,6,0,9,17,14,5,2] [] Required := by
  refine collision 4 7 12 16 38 ?_
  decide +kernel

theorem step130013 : Forces 17 181 17 [1,3,8,0,15,13,10,16,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step156545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156547⟩, True.intro⟩, step156548⟩, True.intro⟩, step156549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130014 : Forces 17 181 17 [1,3,8,0,15,13,10,0,16,6,0,9,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b0d98b50c5a4a94838841868a41852082902),(2,p 0xd6b4b96b5084202108)] ?_
  decide +kernel

theorem step130015 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,6,16,9,0,14,5,2] [] Required := by
  refine priced 9998 [(833,p 0x8506b06b5635aa32a94838841868a41852082902),(834,p 0x6b5a5512107122106),(833,p 0x1ad69544841c2108)] ?_
  decide +kernel

theorem step130016 : Forces 17 181 17 [1,3,8,0,15,13,10,0,0,6,0,9,16,14,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x366ad4655290710830841468a41852082902),(526,p 0xc96b51544841c2108),(526,p 0x264210)] ?_
  decide +kernel

theorem step102818 : Forces 17 181 16 [1,3,8,0,15,13,10,0,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step130011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130013⟩, step130014⟩, True.intro⟩, step130015⟩, True.intro⟩, step130016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130017 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,6,0,9,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x2141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x2141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x109ad619316a2e525025271e58841842082102),(4,p 0x35ad325ad429291a2108),(2,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step130018 : Forces 17 181 17 [1,3,8,16,0,13,10,15,0,6,0,9,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x1b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step156550 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,6,0,9,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262502d2714930949478c41862083102),(4,p 0x8506b109ab5192d2816938a49878c41862083102),(12,p 0x8506b0e9ab5192d2814938949878c41852082902),(8,p 0x426b5864c5a8b94940949c58841842082102),(4,p 0xd6b4c96b50a4a42108),(2,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step156551 : Forces 17 181 18 [1,3,8,17,16,13,10,15,0,6,0,9,0,14,5,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step156552 : Forces 17 181 18 [1,3,8,0,16,13,10,15,17,6,0,9,0,14,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step156553 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,6,17,9,0,14,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step156554 : Forces 17 181 18 [1,3,8,0,16,13,10,15,0,6,0,9,17,14,5,2] [] Required := by
  refine collision 5 8 12 16 38 ?_
  decide +kernel

theorem step130019 : Forces 17 181 17 [1,3,8,0,16,13,10,15,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step156550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156552⟩, True.intro⟩, step156553⟩, True.intro⟩, step156554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130020 : Forces 17 181 17 [1,3,8,0,0,13,10,15,16,6,0,9,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step130021 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,6,16,9,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step130022 : Forces 17 181 17 [1,3,8,0,0,13,10,15,0,6,0,9,16,14,5,2] [] Required := by
  refine collision 6 8 11 13 25 ?_
  decide +kernel

theorem step102819 : Forces 17 181 16 [1,3,8,0,0,13,10,15,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step130017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130018⟩, step130019⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130020⟩, True.intro⟩, step130021⟩, True.intro⟩, step130022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102820 : Forces 17 181 16 [1,3,8,0,0,13,10,0,15,6,0,9,0,14,5,2] [] Required := by
  refine collision 8 10 13 16 21 ?_
  decide +kernel

theorem step102821 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,6,15,9,0,14,5,2] [] Required := by
  refine collision 9 11 13 16 21 ?_
  decide +kernel

theorem step102822 : Forces 17 181 16 [1,3,8,0,0,13,10,0,0,6,0,9,15,14,5,2] [] Required := by
  refine priced 10002 [(588,p 0x6cd5a8caa4a0e21061e68a41852082902),(883,p 0x64c5a8baa4a0e21061e58841842082102),(294,p 0x325ad455121071a2108)] ?_
  decide +kernel

theorem step82136 : Forces 17 181 15 [1,3,8,0,0,13,10,0,0,6,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step102816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102817⟩, step102818⟩, True.intro⟩, True.intro⟩, step102819⟩, step102820⟩, True.intro⟩, step102821⟩, True.intro⟩, step102822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65662 : Forces 17 181 14 [1,3,8,0,0,13,10,0,0,6,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step82129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82130⟩, step82131⟩, True.intro⟩, True.intro⟩, step82132⟩, step82133⟩, True.intro⟩, step82134⟩, True.intro⟩, step82135⟩, step82136⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
