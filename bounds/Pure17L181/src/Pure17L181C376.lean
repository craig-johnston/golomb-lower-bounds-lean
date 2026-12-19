import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78927 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,10,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e54931478c41862083102),(4,p 0x10c2835884d5a8cae5a0e54831478c41862083102),(12,p 0x10c2835874d5a8cae520e4c831478c41852082902),(8,p 0x10c26b5864c5a8baa4a0e44731458841842082102),(4,p 0x426b5a64b5a8aa2420e3c63142108),(2,p 0x109ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step78928 : Forces 17 181 15 [1,3,8,14,13,0,6,0,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x86141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x218506b0e9ab5195ca41c99062873103186),(8,p 0x86135ac3262d45d5250722398a),(4,p 0x2135ad325ad455121071e318a),(2,p 0x84d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step98868 : Forces 17 181 16 [1,3,8,0,13,14,6,0,0,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step98869 : Forces 17 181 16 [1,3,8,15,13,14,6,0,0,10,0,9,0,0,5,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step98870 : Forces 17 181 16 [1,3,8,0,13,14,6,15,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 9998 [(357,p 0x430a0d6213d6a366250312714930a49488e41872083902),(357,p 0x218506b0d9ab519292814938949878a41852082902),(357,p 0x2135ad16b5894a42108),(358,p 0xf9ad68b5ac4a52)] ?_
  decide +kernel

theorem step124458 : Forces 17 181 17 [1,3,8,0,13,14,6,0,15,10,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step124459 : Forces 17 181 17 [1,3,8,16,13,14,6,0,15,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 4 4 6 27 ?_
  decide +kernel

theorem step124460 : Forces 17 181 17 [1,3,8,0,13,14,6,16,15,10,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0x86141ac426ad4356918b40c59c88e41872083902),(384,p 0x218506b0d98b50c5a468a41852082902),(1154,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step124461 : Forces 17 181 17 [1,3,8,0,13,14,6,0,15,10,16,9,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step124462 : Forces 17 181 17 [1,3,8,0,13,14,6,0,15,10,0,9,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step152765 : Forces 17 181 18 [1,3,8,0,13,14,6,0,15,10,0,9,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step152766 : Forces 17 181 18 [1,3,8,17,13,14,6,0,15,10,0,9,0,16,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step152767 : Forces 17 181 18 [1,3,8,0,13,14,6,17,15,10,0,9,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step152768 : Forces 17 181 18 [1,3,8,0,13,14,6,0,15,10,17,9,0,16,5,2] [] Required := by
  refine collision 4 6 9 11 27 ?_
  decide +kernel

theorem step152769 : Forces 17 181 18 [1,3,8,0,13,14,6,0,15,10,0,9,17,16,5,2] [] Required := by
  refine collision 4 7 12 14 33 ?_
  decide +kernel

theorem step124463 : Forces 17 181 17 [1,3,8,0,13,14,6,0,15,10,0,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step152765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152767⟩, True.intro⟩, True.intro⟩, step152768⟩, True.intro⟩, step152769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98871 : Forces 17 181 16 [1,3,8,0,13,14,6,0,15,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124460⟩, True.intro⟩, True.intro⟩, step124461⟩, True.intro⟩, step124462⟩, step124463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98872 : Forces 17 181 16 [1,3,8,0,13,14,6,0,0,10,15,9,0,0,5,2] [] Required := by
  refine priced 10007 [(139,p 0x430a0d6106ac83546d9310716830a41489041872083902),(278,p 0x430a0d6106ac83546d92d0714830941488e41872083902),(139,p 0x430a0d6106ac73546d72d0714830941478e41872083902),(555,p 0x109ad69544841c2108),(278,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step98873 : Forces 17 181 16 [1,3,8,0,13,14,6,0,0,10,0,9,15,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x42839a41cc4282d46d9310714830a41488e41872083902),(571,p 0x42839a41cc366ad4655290712830841468a41852082902)] ?_
  decide +kernel

theorem step98874 : Forces 17 181 16 [1,3,8,0,13,14,6,0,0,10,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78929 : Forces 17 181 15 [1,3,8,0,13,14,6,0,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98870⟩, step98871⟩, True.intro⟩, step98872⟩, True.intro⟩, step98873⟩, step98874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98875 : Forces 17 181 16 [1,3,8,0,13,0,6,14,0,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step98876 : Forces 17 181 16 [1,3,8,15,13,0,6,14,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d272a498a1cc40c61863083182),(4,p 0x430a0d621356a325a502d272a418a1cc40c61863083182),(12,p 0x10c2835874d5a8c96940a49c99062873103186),(8,p 0x4309ad619316a2e5250252722398a),(4,p 0x2135ad325ad429291e318a),(2,p 0x2135ad16b5894a4318c)] ?_
  decide +kernel

theorem step98877 : Forces 17 181 16 [1,3,8,0,13,15,6,14,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(364,p 0x430a0d6213d6a366250312714930a49488e41872083902),(363,p 0x218506b0d9ab519292814938949868a41852082902),(546,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step98878 : Forces 17 181 16 [1,3,8,0,13,0,6,14,15,10,0,9,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x218506b0d9ab50c5a45ad04c831478a41852082902),(1,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step124464 : Forces 17 181 17 [1,3,8,0,13,0,6,14,0,10,15,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step124465 : Forces 17 181 17 [1,3,8,16,13,0,6,14,0,10,15,9,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124466 : Forces 17 181 17 [1,3,8,0,13,16,6,14,0,10,15,9,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x218506b0835641aa366250312714930a49488e41872083902)] ?_
  decide +kernel

theorem step124467 : Forces 17 181 17 [1,3,8,0,13,0,6,14,16,10,15,9,0,0,5,2] [] Required := by
  refine priced 10003 [(331,p 0x86141ac20d58f6a86b5254a31488e41872083902),(413,p 0x430a0d60d6ac6b544c831468a41852082902),(82,p 0x2184e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step124468 : Forces 17 181 17 [1,3,8,0,13,0,6,14,0,10,15,9,16,0,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step152770 : Forces 17 181 18 [1,3,8,0,13,0,6,14,0,10,15,9,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x10a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x10a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x426b585ca4a04a4e44731458841842082102),(4,p 0xd6b452523c63142108),(2,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step152771 : Forces 17 181 18 [1,3,8,17,13,0,6,14,0,10,15,9,0,16,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step152772 : Forces 17 181 18 [1,3,8,0,13,17,6,14,0,10,15,9,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step171119 : Forces 17 181 19 [1,3,8,0,13,0,6,14,17,10,15,9,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step171120 : Forces 17 181 19 [1,3,8,18,13,0,6,14,17,10,15,9,0,16,5,2] [] Required := by
  refine collision 1 5 8 11 42 ?_
  decide +kernel

theorem step171121 : Forces 17 181 19 [1,3,8,0,13,18,6,14,17,10,15,9,0,16,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step171122 : Forces 17 181 19 [1,3,8,0,13,0,6,14,17,10,15,9,18,16,5,2] [] Required := by
  refine collision 7 10 12 16 41 ?_
  decide +kernel

theorem step152773 : Forces 17 181 18 [1,3,8,0,13,0,6,14,17,10,15,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step171119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171120⟩, True.intro⟩, step171121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152774 : Forces 17 181 18 [1,3,8,0,13,0,6,14,0,10,15,9,17,16,5,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0524e44831468a41852082902),(2,p 0x94a4318c)] ?_
  decide +kernel

theorem step124469 : Forces 17 181 17 [1,3,8,0,13,0,6,14,0,10,15,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step152770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152771⟩, True.intro⟩, step152772⟩, True.intro⟩, True.intro⟩, step152773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98879 : Forces 17 181 16 [1,3,8,0,13,0,6,14,0,10,15,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124465⟩, True.intro⟩, step124466⟩, True.intro⟩, True.intro⟩, step124467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124468⟩, step124469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98880 : Forces 17 181 16 [1,3,8,0,13,0,6,14,0,10,0,9,15,0,5,2] [] Required := by
  refine priced 10005 [(174,p 0x42839a41cc4282d46cc4a0624e5ca31488e41872083902),(348,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(435,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(347,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step98881 : Forces 17 181 16 [1,3,8,0,13,0,6,14,0,10,0,9,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step78930 : Forces 17 181 15 [1,3,8,0,13,0,6,14,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98876⟩, True.intro⟩, step98877⟩, True.intro⟩, True.intro⟩, step98878⟩, True.intro⟩, step98879⟩, True.intro⟩, step98880⟩, step98881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98882 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step98883 : Forces 17 181 16 [1,3,8,15,13,0,6,0,14,10,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d072a498a1cc40c61863083182),(4,p 0x430a0d621356a18b4972d072a418a1cc40c61863083182),(12,p 0x10c2835874d5a862d25ca41c99062873103186),(8,p 0x4309ad619316a16b495250722398a),(4,p 0x84d6b4c96b51121071e318a),(2,p 0x2135ad16b588420318c)] ?_
  decide +kernel

theorem step124470 : Forces 17 181 17 [1,3,8,0,13,15,6,0,14,10,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step124471 : Forces 17 181 17 [1,3,8,16,13,15,6,0,14,10,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step124472 : Forces 17 181 17 [1,3,8,0,13,15,6,16,14,10,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0x86141ac4272d4356918b40c59c88e41872083902),(384,p 0x218506b0d9ab50c5a468a41852082902),(385,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step124473 : Forces 17 181 17 [1,3,8,0,13,15,6,0,14,10,16,9,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step124474 : Forces 17 181 17 [1,3,8,0,13,15,6,0,14,10,0,9,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step124475 : Forces 17 181 17 [1,3,8,0,13,15,6,0,14,10,0,9,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98884 : Forces 17 181 16 [1,3,8,0,13,15,6,0,14,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124472⟩, True.intro⟩, True.intro⟩, step124473⟩, True.intro⟩, step124474⟩, step124475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98885 : Forces 17 181 16 [1,3,8,0,13,0,6,15,14,10,0,9,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x218506b0d9ab50c5a45ad04c831478a41852082902),(1,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98886 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,10,15,9,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step98887 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,10,0,9,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step124476 : Forces 17 181 17 [1,3,8,0,13,0,6,0,14,10,0,9,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e54931478c41862083102),(4,p 0x2141ac426ad431692e5a0e54831478c41862083102),(12,p 0x2141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x2135ac3262d42d692a4a0e44731458841842082102),(4,p 0x1ad6992d6a22420e3c63142108),(2,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step124477 : Forces 17 181 17 [1,3,8,16,13,0,6,0,14,10,0,9,0,15,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step124478 : Forces 17 181 17 [1,3,8,0,13,16,6,0,14,10,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124479 : Forces 17 181 17 [1,3,8,0,13,0,6,16,14,10,0,9,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step152775 : Forces 17 181 18 [1,3,8,0,13,0,6,0,14,10,16,9,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152776 : Forces 17 181 18 [1,3,8,17,13,0,6,0,14,10,16,9,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step171123 : Forces 17 181 19 [1,3,8,0,13,17,6,0,14,10,16,9,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step171124 : Forces 17 181 19 [1,3,8,18,13,17,6,0,14,10,16,9,0,15,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step171125 : Forces 17 181 19 [1,3,8,0,13,17,6,18,14,10,16,9,0,15,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step171126 : Forces 17 181 19 [1,3,8,0,13,17,6,0,14,10,16,9,18,15,5,2] [] Required := by
  refine collision 8 11 12 16 40 ?_
  decide +kernel

theorem step152777 : Forces 17 181 18 [1,3,8,0,13,17,6,0,14,10,16,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step171123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171127 : Forces 17 181 19 [1,3,8,0,13,0,6,17,14,10,16,9,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step171128 : Forces 17 181 19 [1,3,8,18,13,0,6,17,14,10,16,9,0,15,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step171129 : Forces 17 181 19 [1,3,8,0,13,18,6,17,14,10,16,9,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step171130 : Forces 17 181 19 [1,3,8,0,13,0,6,17,14,10,16,9,18,15,5,2] [] Required := by
  refine collision 8 11 12 16 40 ?_
  decide +kernel

theorem step152778 : Forces 17 181 18 [1,3,8,0,13,0,6,17,14,10,16,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step171127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171128⟩, True.intro⟩, step171129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152779 : Forces 17 181 18 [1,3,8,0,13,0,6,0,14,10,16,9,17,15,5,2] [] Required := by
  refine collision 9 11 11 13 26 ?_
  decide +kernel

theorem step124480 : Forces 17 181 17 [1,3,8,0,13,0,6,0,14,10,16,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step152775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152776⟩, True.intro⟩, step152777⟩, True.intro⟩, step152778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124481 : Forces 17 181 17 [1,3,8,0,13,0,6,0,14,10,0,9,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad431692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step98888 : Forces 17 181 16 [1,3,8,0,13,0,6,0,14,10,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step124476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124477⟩, True.intro⟩, step124478⟩, True.intro⟩, step124479⟩, True.intro⟩, True.intro⟩, step124480⟩, True.intro⟩, step124481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78931 : Forces 17 181 15 [1,3,8,0,13,0,6,0,14,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98883⟩, True.intro⟩, step98884⟩, True.intro⟩, step98885⟩, True.intro⟩, True.intro⟩, step98886⟩, True.intro⟩, step98887⟩, step98888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98889 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,10,14,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step98890 : Forces 17 181 16 [1,3,8,15,13,0,6,0,0,10,14,9,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step98891 : Forces 17 181 16 [1,3,8,0,13,15,6,0,0,10,14,9,0,0,5,2] [] Required := by
  refine priced 10007 [(139,p 0x430a0d6106ac83546d9310716830a41489041872083902),(278,p 0x430a0d6106ac83546d92d0714830941488e41872083902),(139,p 0x430a0d6106ac73546d72d0714830941478e41872083902),(555,p 0x109ad69544841c2108),(278,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step124482 : Forces 17 181 17 [1,3,8,0,13,0,6,15,0,10,14,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step124483 : Forces 17 181 17 [1,3,8,16,13,0,6,15,0,10,14,9,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step124484 : Forces 17 181 17 [1,3,8,0,13,16,6,15,0,10,14,9,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x218506b0835641aa366250312714930a49488e41872083902)] ?_
  decide +kernel

theorem step124485 : Forces 17 181 17 [1,3,8,0,13,0,6,15,16,10,14,9,0,0,5,2] [] Required := by
  refine priced 10003 [(331,p 0x86141ac20d58f6a86b5254a31488e41872083902),(413,p 0x430a0d60d6ac6b544c831468a41852082902),(82,p 0x2184e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step124486 : Forces 17 181 17 [1,3,8,0,13,0,6,15,0,10,14,9,16,0,5,2] [] Required := by
  refine priced 9996 [(508,p 0x2141cd20e61072c83946cc4a0624e54931488e41872083902),(170,p 0x85073473985ca4a04a4e44731458a41852082902),(847,p 0xe7384a52)] ?_
  decide +kernel

theorem step124487 : Forces 17 181 17 [1,3,8,0,13,0,6,15,0,10,14,9,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98892 : Forces 17 181 16 [1,3,8,0,13,0,6,15,0,10,14,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124483⟩, True.intro⟩, step124484⟩, True.intro⟩, True.intro⟩, step124485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124486⟩, step124487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124488 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,10,14,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124489 : Forces 17 181 17 [1,3,8,16,13,0,6,0,15,10,14,9,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step124490 : Forces 17 181 17 [1,3,8,0,13,16,6,0,15,10,14,9,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x218506b0835641aa1ad499310716830a41478e41872083902),(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(2,p 0x109ad6884202108)] ?_
  decide +kernel

theorem step124491 : Forces 17 181 17 [1,3,8,0,13,0,6,16,15,10,14,9,0,0,5,2] [] Required := by
  refine priced 10003 [(331,p 0x86141ac20d58f6a86b5254a31488e41872083902),(413,p 0x430a0d60d6ac6b544c831468a41852082902),(82,p 0x2184e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step124492 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,10,14,9,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step124493 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,10,14,9,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98893 : Forces 17 181 16 [1,3,8,0,13,0,6,0,15,10,14,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124489⟩, True.intro⟩, step124490⟩, True.intro⟩, step124491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124492⟩, step124493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98894 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,10,14,9,15,0,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step98895 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,10,14,9,0,15,5,2] [] Required := by
  refine priced 9998 [(238,p 0x2141ac20d5906a8db2620e54931488e41872083902),(476,p 0x2141ac1ad58d6a8caa520e44831468a41852082902),(476,p 0xd6b4aa2420e1cc6122106),(715,p 0x35ad2a89083873182108)] ?_
  decide +kernel

theorem step78932 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,10,14,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98890⟩, True.intro⟩, step98891⟩, True.intro⟩, step98892⟩, step98893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98894⟩, step98895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78933 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,10,0,9,14,0,5,2] [] Required := by
  refine priced 9995 [(101,p 0x85073483988505a8db25a0e54a31488e41872083902),(67,p 0x85073483988505a8db25a0e54931488e41872083902),(100,p 0x850734839884f5a8db25a0e54931488e41872083902),(202,p 0x85073483986cd5a8cae520e4c831468a41852082902),(402,p 0x85073483986cd5a8baa520e44831468a41852082902),(638,p 0xe7385ad64c8420318c)] ?_
  decide +kernel

theorem step98896 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,10,0,9,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e54931478c41862083102),(4,p 0x42835884d5a8cae5a0e54831478c41862083102),(12,p 0x42835874d5a8cae520e4c831478c41852082902),(8,p 0x426b5864c5a8baa4a0e44731458841842082102),(4,p 0x6b5a64b5a8aa2420e3c63142108),(2,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step98897 : Forces 17 181 16 [1,3,8,15,13,0,6,0,0,10,0,9,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x2141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x8506b0e9ab5195ca41c99062873103186),(8,p 0x2135ac3262d45d5250722398a),(4,p 0x35ad325ad455121071e318a),(2,p 0xd6b45ad64c8420318c)] ?_
  decide +kernel

theorem step98898 : Forces 17 181 16 [1,3,8,0,13,15,6,0,0,10,0,9,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step98899 : Forces 17 181 16 [1,3,8,0,13,0,6,15,0,10,0,9,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step124494 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,10,0,9,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e54931478c41862083102),(4,p 0x2141ac426ad431692e5a0e54831478c41862083102),(12,p 0x2141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x2135ac3262d42d692a4a0e44731458841842082102),(4,p 0x1ad6992d6a22420e3c63142108),(2,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step124495 : Forces 17 181 17 [1,3,8,16,13,0,6,0,15,10,0,9,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a862d25ca41c99062873103186),(769,p 0x6cd6b0c96b51321071e318a)] ?_
  decide +kernel

theorem step152780 : Forces 17 181 18 [1,3,8,0,13,16,6,0,15,10,0,9,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step152781 : Forces 17 181 18 [1,3,8,17,13,16,6,0,15,10,0,9,0,14,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step152782 : Forces 17 181 18 [1,3,8,0,13,16,6,17,15,10,0,9,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac2108)] ?_
  decide +kernel

theorem step171131 : Forces 17 181 19 [1,3,8,0,13,16,6,0,15,10,17,9,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step171132 : Forces 17 181 19 [1,3,8,18,13,16,6,0,15,10,17,9,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step177730 : Forces 17 181 21 [1,3,8,0,13,16,6,18,15,10,17,9,0,14,5,2] [20] Required := by
  refine priced 282 [(8,p 0x2141ac20d58d6a878c41862083102),(12,p 0x2141ac1cd58d6a878c41852082902),(8,p 0x84d6b058841842082102),(6,p 0xd6b42108)] ?_
  decide +kernel

theorem step177731 : Forces 17 181 21 [1,3,8,20,13,16,6,18,15,10,17,9,0,14,5,2] [] Required := by
  refine collision 1 6 7 11 60 ?_
  decide +kernel

theorem step177732 : Forces 17 181 21 [1,3,8,0,13,16,6,18,15,10,17,9,20,14,5,2] [] Required := by
  refine collision 6 9 12 15 39 ?_
  decide +kernel

theorem step176817 : Forces 17 181 20 [1,3,8,0,13,16,6,18,15,10,17,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step177730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177732⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171133 : Forces 17 181 19 [1,3,8,0,13,16,6,18,15,10,17,9,0,14,5,2] [] Required := by
  refine advance 13 15 ?_ step176817
  decide +kernel

theorem step171134 : Forces 17 181 19 [1,3,8,0,13,16,6,0,15,10,17,9,18,14,5,2] [] Required := by
  refine collision 9 11 11 13 27 ?_
  decide +kernel

theorem step152783 : Forces 17 181 18 [1,3,8,0,13,16,6,0,15,10,17,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step171131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152784 : Forces 17 181 18 [1,3,8,0,13,16,6,0,15,10,0,9,17,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step124496 : Forces 17 181 17 [1,3,8,0,13,16,6,0,15,10,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step152780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152782⟩, True.intro⟩, True.intro⟩, step152783⟩, True.intro⟩, step152784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124497 : Forces 17 181 17 [1,3,8,0,13,0,6,16,15,10,0,9,0,14,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283586cc5a862d244831468a41852082902),(2,p 0x35ad16b5873182108)] ?_
  decide +kernel

theorem step124498 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,10,16,9,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step124499 : Forces 17 181 17 [1,3,8,0,13,0,6,0,15,10,0,9,16,14,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step98900 : Forces 17 181 16 [1,3,8,0,13,0,6,0,15,10,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step124494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124495⟩, True.intro⟩, step124496⟩, True.intro⟩, step124497⟩, True.intro⟩, True.intro⟩, step124498⟩, True.intro⟩, step124499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98901 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,10,15,9,0,14,5,2] [] Required := by
  refine priced 9998 [(238,p 0x2141ac20d5906a8db2620e54931488e41872083902),(476,p 0x2141ac1ad58d6a8caa520e44831468a41852082902),(476,p 0xd6b4aa2420e1cc6122106),(715,p 0x35ad2a89083873182108)] ?_
  decide +kernel

theorem step98902 : Forces 17 181 16 [1,3,8,0,13,0,6,0,0,10,0,9,15,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cc5a8baa520e44731458a41852082902),(1,p 0x64b5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step78934 : Forces 17 181 15 [1,3,8,0,13,0,6,0,0,10,0,9,0,14,5,2] [] Required := by
  refine splitGap ?_ step98896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98897⟩, True.intro⟩, step98898⟩, True.intro⟩, step98899⟩, step98900⟩, True.intro⟩, step98901⟩, True.intro⟩, step98902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61976 : Forces 17 181 14 [1,3,8,0,13,0,6,0,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step78927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78928⟩, True.intro⟩, step78929⟩, True.intro⟩, step78930⟩, step78931⟩, True.intro⟩, step78932⟩, True.intro⟩, step78933⟩, step78934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78935 : Forces 17 181 15 [1,3,8,0,0,13,6,0,0,10,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e29062678c41862083102),(4,p 0x10c2835884d5a8cae5a0e29062278c41862083102),(12,p 0x10c2835874d5a8cae520e25062278c41852082902),(8,p 0x10c26b5864c5a8baa4a0e21061e58841842082102),(4,p 0x2135ad325ad455121071a2108),(2,p 0x2135ad16b5932108162108)] ?_
  decide +kernel

theorem step78936 : Forces 17 181 15 [1,3,8,14,0,13,6,0,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad465729071283111ca40c51852882942),(769,p 0x216cd6b0c96b5154c841c314a)] ?_
  decide +kernel

theorem step78937 : Forces 17 181 15 [1,3,8,0,14,13,6,0,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 73 [(1,p 0x86141ac4272d46d9310714830a41488e41872083902),(2,p 0x86141ac4272d46d92d0714830941488e41872083902),(2,p 0x86141ac366ad4655290712830841478c41852082902),(8,p 0x3e6b5a2d6b264210)] ?_
  decide +kernel

theorem step98903 : Forces 17 181 16 [1,3,8,0,0,13,6,14,0,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step98904 : Forces 17 181 16 [1,3,8,15,0,13,6,14,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step98905 : Forces 17 181 16 [1,3,8,0,15,13,6,14,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(364,p 0x430a0d6213d6a366250312714930a49488e41872083902),(363,p 0x218506b0d9ab519292814938949868a41852082902),(546,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step124500 : Forces 17 181 17 [1,3,8,0,0,13,6,14,15,10,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step124501 : Forces 17 181 17 [1,3,8,16,0,13,6,14,15,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad4316916b4111ca40c51852882942),(769,p 0x10b66b5864b5a8314a)] ?_
  decide +kernel

theorem step124502 : Forces 17 181 17 [1,3,8,0,16,13,6,14,15,10,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step124503 : Forces 17 181 17 [1,3,8,0,0,13,6,14,15,10,16,9,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step124504 : Forces 17 181 17 [1,3,8,0,0,13,6,14,15,10,0,9,16,0,5,2] [] Required := by
  refine collision 8 10 11 13 25 ?_
  decide +kernel

theorem step124505 : Forces 17 181 17 [1,3,8,0,0,13,6,14,15,10,0,9,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b162108)] ?_
  decide +kernel

theorem step98906 : Forces 17 181 16 [1,3,8,0,0,13,6,14,15,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124501⟩, step124502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124503⟩, True.intro⟩, step124504⟩, step124505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98907 : Forces 17 181 16 [1,3,8,0,0,13,6,14,0,10,15,9,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(238,p 0x430a0d6106ac83546cc4a0624e29262688e41872083902),(357,p 0x42e9ad61525281a48841842082102),(357,p 0x10b66b582929162108),(120,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step98908 : Forces 17 181 16 [1,3,8,0,0,13,6,14,0,10,0,9,15,0,5,2] [] Required := by
  refine priced 9999 [(155,p 0x42839a41cc4282d46cc4a0624e2d262688e41872083902),(775,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(155,p 0x10738c96b50a4a45922106),(78,p 0x41ce325ad42529162108)] ?_
  decide +kernel

theorem step98909 : Forces 17 181 16 [1,3,8,0,0,13,6,14,0,10,0,9,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step78938 : Forces 17 181 15 [1,3,8,0,0,13,6,14,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98904⟩, step98905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98906⟩, True.intro⟩, step98907⟩, True.intro⟩, step98908⟩, step98909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98910 : Forces 17 181 16 [1,3,8,0,0,13,6,0,14,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step98911 : Forces 17 181 16 [1,3,8,15,0,13,6,0,14,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a18b49729071283111ca40c51852882942),(769,p 0x85b35ac325ad44c841c314a)] ?_
  decide +kernel

theorem step124506 : Forces 17 181 17 [1,3,8,0,15,13,6,0,14,10,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step124507 : Forces 17 181 17 [1,3,8,16,15,13,6,0,14,10,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step124508 : Forces 17 181 17 [1,3,8,0,15,13,6,16,14,10,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(385,p 0x86141ac426ad4356918b40c59c88e41872083902),(384,p 0x218506b0d98b50c5a468a41852082902),(1154,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step124509 : Forces 17 181 17 [1,3,8,0,15,13,6,0,14,10,16,9,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step124510 : Forces 17 181 17 [1,3,8,0,15,13,6,0,14,10,0,9,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step152785 : Forces 17 181 18 [1,3,8,0,15,13,6,0,14,10,0,9,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step152786 : Forces 17 181 18 [1,3,8,17,15,13,6,0,14,10,0,9,0,16,5,2] [] Required := by
  refine collision 1 4 4 6 28 ?_
  decide +kernel

theorem step152787 : Forces 17 181 18 [1,3,8,0,15,13,6,17,14,10,0,9,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step171135 : Forces 17 181 19 [1,3,8,0,15,13,6,0,14,10,17,9,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step171136 : Forces 17 181 19 [1,3,8,18,15,13,6,0,14,10,17,9,0,16,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step171137 : Forces 17 181 19 [1,3,8,0,15,13,6,18,14,10,17,9,0,16,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step171138 : Forces 17 181 19 [1,3,8,0,15,13,6,0,14,10,17,9,18,16,5,2] [] Required := by
  refine collision 8 11 12 16 41 ?_
  decide +kernel

theorem step152788 : Forces 17 181 18 [1,3,8,0,15,13,6,0,14,10,17,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step171135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152789 : Forces 17 181 18 [1,3,8,0,15,13,6,0,14,10,0,9,17,16,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step124511 : Forces 17 181 17 [1,3,8,0,15,13,6,0,14,10,0,9,0,16,5,2] [] Required := by
  refine splitGap ?_ step152785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152787⟩, True.intro⟩, True.intro⟩, step152788⟩, True.intro⟩, step152789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98912 : Forces 17 181 16 [1,3,8,0,15,13,6,0,14,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124508⟩, True.intro⟩, True.intro⟩, step124509⟩, True.intro⟩, step124510⟩, step124511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124512 : Forces 17 181 17 [1,3,8,0,0,13,6,15,14,10,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step124513 : Forces 17 181 17 [1,3,8,16,0,13,6,15,14,10,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step124514 : Forces 17 181 17 [1,3,8,0,16,13,6,15,14,10,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step124515 : Forces 17 181 17 [1,3,8,0,0,13,6,15,14,10,16,9,0,0,5,2] [] Required := by
  refine collision 6 9 9 12 35 ?_
  decide +kernel

theorem step124516 : Forces 17 181 17 [1,3,8,0,0,13,6,15,14,10,0,9,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a862d22d682268a41852082902)] ?_
  decide +kernel

theorem step124517 : Forces 17 181 17 [1,3,8,0,0,13,6,15,14,10,0,9,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step98913 : Forces 17 181 16 [1,3,8,0,0,13,6,15,14,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124513⟩, step124514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124515⟩, True.intro⟩, step124516⟩, step124517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98914 : Forces 17 181 16 [1,3,8,0,0,13,6,0,14,10,15,9,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step98915 : Forces 17 181 16 [1,3,8,0,0,13,6,0,14,10,0,9,15,0,5,2] [] Required := by
  refine collision 8 10 11 13 24 ?_
  decide +kernel

theorem step98916 : Forces 17 181 16 [1,3,8,0,0,13,6,0,14,10,0,9,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step78939 : Forces 17 181 15 [1,3,8,0,0,13,6,0,14,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98911⟩, step98912⟩, True.intro⟩, True.intro⟩, step98913⟩, True.intro⟩, True.intro⟩, step98914⟩, True.intro⟩, step98915⟩, step98916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78940 : Forces 17 181 15 [1,3,8,0,0,13,6,0,0,10,14,9,0,0,5,2] [] Required := by
  refine priced 9996 [(60,p 0x86141ac20d5906a8db6620e2d062a88e41872083902),(90,p 0x86141ac20d5906a8db2620e2d062688e41872083902),(240,p 0x86141ac20d5906a8db2620e29062688e41872083902),(90,p 0x86141ac20d58d6a8db2620e29062688e41872083902),(271,p 0x10b66b5855121071a48841842082102),(751,p 0x10b66b585512107162108)] ?_
  decide +kernel

theorem step78941 : Forces 17 181 15 [1,3,8,0,0,13,6,0,0,10,0,9,14,0,5,2] [] Required := by
  refine priced 9996 [(31,p 0x85073483988505a8db6620e2d062a88e41872083902),(126,p 0x85073483988505a8db25a0e29062688e41872083902),(62,p 0x850734839884e5a8db25a0e29062678e41872083902),(565,p 0x85073483986cd5a8caa520e25062268a41852082902),(250,p 0x85073473986cc5a8baa4a0e21061e58841842082102),(63,p 0xb5ac4210)] ?_
  decide +kernel

theorem step78942 : Forces 17 181 15 [1,3,8,0,0,13,6,0,0,10,0,9,0,14,5,2] [] Required := by
  refine collision 5 7 13 15 19 ?_
  decide +kernel

theorem step61977 : Forces 17 181 14 [1,3,8,0,0,13,6,0,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step78935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78936⟩, step78937⟩, True.intro⟩, True.intro⟩, step78938⟩, step78939⟩, True.intro⟩, step78940⟩, True.intro⟩, step78941⟩, step78942⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
