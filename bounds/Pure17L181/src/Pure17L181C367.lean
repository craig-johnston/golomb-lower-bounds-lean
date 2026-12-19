import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78767 : Forces 17 181 15 [1,3,8,0,0,0,6,13,0,9,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step78768 : Forces 17 181 15 [1,3,8,14,0,0,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step98539 : Forces 17 181 16 [1,3,8,0,14,0,6,13,0,9,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step98540 : Forces 17 181 16 [1,3,8,15,14,0,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c96940a49c99062873103186),(769,p 0x216cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step124008 : Forces 17 181 17 [1,3,8,0,14,15,6,13,0,9,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step124009 : Forces 17 181 17 [1,3,8,16,14,15,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab519312816938a4984a4a),(4,p 0x10c2835884d5a8c96940b49c524c),(12,p 0x10c2835874d5a8c96940a49c4a4c),(8,p 0x86135ac3262d45ca4a04a4e),(4,p 0x426b5a64b5a85252),(2,p 0x109ad68b5ac4a52)] ?_
  decide +kernel

theorem step124010 : Forces 17 181 17 [1,3,8,0,14,15,6,13,16,9,0,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step124011 : Forces 17 181 17 [1,3,8,0,14,15,6,13,0,9,16,10,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step124012 : Forces 17 181 17 [1,3,8,0,14,15,6,13,0,9,0,10,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step124013 : Forces 17 181 17 [1,3,8,0,14,15,6,13,0,9,0,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98541 : Forces 17 181 16 [1,3,8,0,14,15,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step124008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124010⟩, True.intro⟩, step124011⟩, True.intro⟩, step124012⟩, step124013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98542 : Forces 17 181 16 [1,3,8,0,14,0,6,13,15,9,0,10,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x218506b0d9ab50c5a45ad04c831478a41852082902),(1,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step124014 : Forces 17 181 17 [1,3,8,0,14,0,6,13,0,9,15,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step124015 : Forces 17 181 17 [1,3,8,16,14,0,6,13,0,9,15,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step124016 : Forces 17 181 17 [1,3,8,0,14,16,6,13,0,9,15,10,0,0,5,2] [] Required := by
  refine priced 10003 [(171,p 0x218506b0835641aa366250312716930a49489041882084102),(342,p 0x218506b0835641aa366250312716930a49488e41872083902),(769,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step124017 : Forces 17 181 17 [1,3,8,0,14,0,6,13,16,9,15,10,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step124018 : Forces 17 181 17 [1,3,8,0,14,0,6,13,0,9,15,10,16,0,5,2] [] Required := by
  refine priced 9998 [(253,p 0x2141cd20e61072c83946cc4a0624e54a31488e41872083902),(253,p 0x850734839864b4a0524e4c831468a41852082902),(380,p 0x85073483985ca4a0524e44831468a41852082902),(506,p 0x1ce7094a4318c)] ?_
  decide +kernel

theorem step124019 : Forces 17 181 17 [1,3,8,0,14,0,6,13,0,9,15,10,0,16,5,2] [] Required := by
  refine priced 9998 [(476,p 0x10a0d60d6ac6b5464b4a0524e4c831468a41852082902),(476,p 0x84e6b06b565ca4a0524e44731458a41852082902),(1905,p 0x35ad1294873182108)] ?_
  decide +kernel

theorem step98543 : Forces 17 181 16 [1,3,8,0,14,0,6,13,0,9,15,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step124014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124015⟩, True.intro⟩, step124016⟩, True.intro⟩, True.intro⟩, step124017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124018⟩, step124019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98544 : Forces 17 181 16 [1,3,8,0,14,0,6,13,0,9,0,10,15,0,5,2] [] Required := by
  refine priced 10005 [(174,p 0x42839a41cc4282d46cc4a0624e5ca31488e41872083902),(348,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(435,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(347,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step98545 : Forces 17 181 16 [1,3,8,0,14,0,6,13,0,9,0,10,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step78769 : Forces 17 181 15 [1,3,8,0,14,0,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98540⟩, True.intro⟩, step98541⟩, True.intro⟩, True.intro⟩, step98542⟩, True.intro⟩, step98543⟩, True.intro⟩, step98544⟩, step98545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98546 : Forces 17 181 16 [1,3,8,0,0,14,6,13,0,9,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step98547 : Forces 17 181 16 [1,3,8,15,0,14,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step98548 : Forces 17 181 16 [1,3,8,0,15,14,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(194,p 0x430a0d621416a366250312716930a49489041882084102),(97,p 0x430a0d621396a366250312714930a49488e41872083902),(389,p 0x218506b0d9ab519292814938949868a41852082902),(970,p 0x1f35ad16b5894a42108),(389,p 0xe9ad68b5ac4a52)] ?_
  decide +kernel

theorem step98549 : Forces 17 181 16 [1,3,8,0,0,14,6,13,15,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(136,p 0x430a0d621396a1ab48c5a062ce2d662a88e41872083902),(680,p 0x10c283586cd5a862d22d682268a41852082902),(136,p 0x42e9ad619316a1e58841842082102),(136,p 0x42e9ad619316a1e48841842082102),(341,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step98550 : Forces 17 181 16 [1,3,8,0,0,14,6,13,0,9,15,10,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(238,p 0x430a0d6106ac83546cc4a0624e29262688e41872083902),(357,p 0x42e9ad61525281a48841842082102),(357,p 0x10b66b582929162108),(120,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step98551 : Forces 17 181 16 [1,3,8,0,0,14,6,13,0,9,0,10,15,0,5,2] [] Required := by
  refine priced 9999 [(155,p 0x42839a41cc4282d46cc4a0624e2d262688e41872083902),(775,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(155,p 0x10738c96b50a4a45922106),(78,p 0x41ce325ad42529162108)] ?_
  decide +kernel

theorem step98552 : Forces 17 181 16 [1,3,8,0,0,14,6,13,0,9,0,10,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78770 : Forces 17 181 15 [1,3,8,0,0,14,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98547⟩, step98548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98549⟩, True.intro⟩, step98550⟩, True.intro⟩, step98551⟩, step98552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78771 : Forces 17 181 15 [1,3,8,0,0,0,6,13,14,9,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(762,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(190,p 0x2184d6b0c98b50b5a489e58a41842082102),(191,p 0x2184d6b0c98b50b5a489e58841842082102),(190,p 0x10b66b5864c5a889e58841842082102),(96,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step98553 : Forces 17 181 16 [1,3,8,0,0,0,6,13,0,9,14,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98940b49caa678c41862083102),(4,p 0x86141ac20d58d6a8c96940b49caa278c41862083102),(12,p 0x86141ac1cd58d6a8c96940a49c9a278c41852082902),(8,p 0x2184d6b0b94940949c89e58841842082102),(4,p 0x109ad68a4a479a2108),(2,p 0x109ad6894a46962108)] ?_
  decide +kernel

theorem step98554 : Forces 17 181 16 [1,3,8,15,0,0,6,13,0,9,14,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step98555 : Forces 17 181 16 [1,3,8,0,15,0,6,13,0,9,14,10,0,0,5,2] [] Required := by
  refine priced 5001 [(143,p 0x430a0d6106ac7b546cc4a0624e54931488e41872083902),(204,p 0x430a0d60d6ac6b5464b4a0524e4c831468a41852082902),(61,p 0x2184e6b06b565ca4a0524e44731458a41852082902),(245,p 0x2135ad1294873182108)] ?_
  decide +kernel

theorem step98556 : Forces 17 181 16 [1,3,8,0,0,15,6,13,0,9,14,10,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(238,p 0x430a0d6106ac83546cc4a0624e29262688e41872083902),(357,p 0x42e9ad61525281a48841842082102),(357,p 0x10b66b582929162108),(120,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step98557 : Forces 17 181 16 [1,3,8,0,0,0,6,13,15,9,14,10,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step98558 : Forces 17 181 16 [1,3,8,0,0,0,6,13,0,9,14,10,15,0,5,2] [] Required := by
  refine priced 10001 [(379,p 0x42839a41cc20e590728d98940c49caa688e41872083902),(151,p 0x2141cd20e60e72cc96940a49c9a268a41852082902),(76,p 0x10a0e690730c94940a49c8a258a41852082902),(303,p 0x10a0e68e730b94940949c89e58841842082102)] ?_
  decide +kernel

theorem step98559 : Forces 17 181 16 [1,3,8,0,0,0,6,13,0,9,14,10,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6894a46962108)] ?_
  decide +kernel

theorem step78772 : Forces 17 181 15 [1,3,8,0,0,0,6,13,0,9,14,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98554⟩, step98555⟩, step98556⟩, True.intro⟩, True.intro⟩, step98557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98558⟩, step98559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78773 : Forces 17 181 15 [1,3,8,0,0,0,6,13,0,9,0,10,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a8c94940a49c9a268a41852082902)] ?_
  decide +kernel

theorem step78774 : Forces 17 181 15 [1,3,8,0,0,0,6,13,0,9,0,10,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step61906 : Forces 17 181 14 [1,3,8,0,0,0,6,13,0,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step78767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78768⟩, step78769⟩, step78770⟩, True.intro⟩, True.intro⟩, step78771⟩, True.intro⟩, step78772⟩, True.intro⟩, step78773⟩, step78774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78775 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,9,0,10,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step78776 : Forces 17 181 15 [1,3,8,14,0,0,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step98560 : Forces 17 181 16 [1,3,8,0,14,0,6,0,13,9,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step98561 : Forces 17 181 16 [1,3,8,15,14,0,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d25ca41c99062873103186),(769,p 0x216cd6b0c96b51321071e318a)] ?_
  decide +kernel

theorem step124020 : Forces 17 181 17 [1,3,8,0,14,15,6,0,13,9,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step124021 : Forces 17 181 17 [1,3,8,16,14,15,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step124022 : Forces 17 181 17 [1,3,8,0,14,15,6,16,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step124023 : Forces 17 181 17 [1,3,8,0,14,15,6,0,13,9,16,10,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step124024 : Forces 17 181 17 [1,3,8,0,14,15,6,0,13,9,0,10,16,0,5,2] [] Required := by
  refine priced 9997 [(294,p 0x2141cd20e621396a1ab4992d0714830941478e41872083902),(588,p 0x2141cd20e61b356a18b495290712830841468a41852082902),(589,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step124025 : Forces 17 181 17 [1,3,8,0,14,15,6,0,13,9,0,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98562 : Forces 17 181 16 [1,3,8,0,14,15,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step124020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124022⟩, True.intro⟩, True.intro⟩, step124023⟩, True.intro⟩, step124024⟩, step124025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98563 : Forces 17 181 16 [1,3,8,0,14,0,6,15,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x218506b0d9ab50c5a45ad04c831478a41852082902),(1,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step124026 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,9,15,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124027 : Forces 17 181 17 [1,3,8,16,14,0,6,0,13,9,15,10,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step124028 : Forces 17 181 17 [1,3,8,0,14,16,6,0,13,9,15,10,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step124029 : Forces 17 181 17 [1,3,8,0,14,0,6,16,13,9,15,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step124030 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,9,15,10,16,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10a0e690730839639ca325a0e54931478e41872083902),(2,p 0x850734839839cb2e520e4c831468a41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step152455 : Forces 17 181 18 [1,3,8,0,14,0,6,0,13,9,15,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152456 : Forces 17 181 18 [1,3,8,17,14,0,6,0,13,9,15,10,0,16,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152457 : Forces 17 181 18 [1,3,8,0,14,17,6,0,13,9,15,10,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152458 : Forces 17 181 18 [1,3,8,0,14,0,6,17,13,9,15,10,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step152459 : Forces 17 181 18 [1,3,8,0,14,0,6,0,13,9,15,10,17,16,5,2] [] Required := by
  refine priced 10003 [(233,p 0x325a0e54931478e41872083902),(697,p 0x2a520e44831468a41852082902),(1163,p 0x8420318c)] ?_
  decide +kernel

theorem step124031 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,9,15,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step152455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152456⟩, True.intro⟩, step152457⟩, True.intro⟩, step152458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98564 : Forces 17 181 16 [1,3,8,0,14,0,6,0,13,9,15,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step124026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124027⟩, True.intro⟩, step124028⟩, True.intro⟩, step124029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124030⟩, step124031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98565 : Forces 17 181 16 [1,3,8,0,14,0,6,0,13,9,0,10,15,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step98566 : Forces 17 181 16 [1,3,8,0,14,0,6,0,13,9,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step78777 : Forces 17 181 15 [1,3,8,0,14,0,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98561⟩, True.intro⟩, step98562⟩, True.intro⟩, step98563⟩, True.intro⟩, True.intro⟩, step98564⟩, True.intro⟩, step98565⟩, step98566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98567 : Forces 17 181 16 [1,3,8,0,0,14,6,0,13,9,0,10,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step98568 : Forces 17 181 16 [1,3,8,15,0,14,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(588,p 0x430a0d61b356a18b49729071483111ca40c51862883142),(1177,p 0x85b35ac325ad44c841c314a),(1176,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step124032 : Forces 17 181 17 [1,3,8,0,15,14,6,0,13,9,0,10,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step124033 : Forces 17 181 17 [1,3,8,16,15,14,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step124034 : Forces 17 181 17 [1,3,8,0,15,14,6,16,13,9,0,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step124035 : Forces 17 181 17 [1,3,8,0,15,14,6,0,13,9,16,10,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step124036 : Forces 17 181 17 [1,3,8,0,15,14,6,0,13,9,0,10,16,0,5,2] [] Required := by
  refine priced 9997 [(294,p 0x2141cd20e621396a1ab4992d0714830941478e41872083902),(588,p 0x2141cd20e61b356a18b495290712830841468a41852082902),(589,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step152460 : Forces 17 181 18 [1,3,8,0,15,14,6,0,13,9,0,10,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d621356a18b4992d0714830941478c41862083102),(4,p 0x10a0d621356a18b4972d0714830841478c41862083102),(12,p 0x10a0d61d356a18b497290712830841478c41852082902),(8,p 0x84d6b0c98b50b5a4a92838841858841842082102),(4,p 0x35ad325ad444841c2108),(2,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step152461 : Forces 17 181 18 [1,3,8,17,15,14,6,0,13,9,0,10,0,16,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step152462 : Forces 17 181 18 [1,3,8,0,15,14,6,17,13,9,0,10,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step171039 : Forces 17 181 19 [1,3,8,0,15,14,6,0,13,9,17,10,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step171040 : Forces 17 181 19 [1,3,8,18,15,14,6,0,13,9,17,10,0,16,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step171041 : Forces 17 181 19 [1,3,8,0,15,14,6,18,13,9,17,10,0,16,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b42108)] ?_
  decide +kernel

theorem step171042 : Forces 17 181 19 [1,3,8,0,15,14,6,0,13,9,17,10,18,16,5,2] [] Required := by
  refine collision 8 11 12 15 39 ?_
  decide +kernel

theorem step152463 : Forces 17 181 18 [1,3,8,0,15,14,6,0,13,9,17,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step171039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152464 : Forces 17 181 18 [1,3,8,0,15,14,6,0,13,9,0,10,17,16,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step124037 : Forces 17 181 17 [1,3,8,0,15,14,6,0,13,9,0,10,0,16,5,2] [] Required := by
  refine splitGap ?_ step152460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152462⟩, True.intro⟩, True.intro⟩, step152463⟩, True.intro⟩, step152464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98569 : Forces 17 181 16 [1,3,8,0,15,14,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step124032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124034⟩, True.intro⟩, True.intro⟩, step124035⟩, True.intro⟩, step124036⟩, step124037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98570 : Forces 17 181 16 [1,3,8,0,0,14,6,15,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(136,p 0x430a0d621396a1ab48c5a062ce2d662a88e41872083902),(680,p 0x10c283586cd5a862d22d682268a41852082902),(136,p 0x42e9ad619316a1e58841842082102),(136,p 0x42e9ad619316a1e48841842082102),(341,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step98571 : Forces 17 181 16 [1,3,8,0,0,14,6,0,13,9,15,10,0,0,5,2] [] Required := by
  refine priced 10000 [(315,p 0x430a0d6106ac835435a932620e2d062688e41872083902),(135,p 0x430a0d6106ac7b5435a932620e29062678e41872083902),(181,p 0x218506b06b5635aa2a520e25061e68a41852082902),(90,p 0x42d9ad61121071648841842082102),(495,p 0x109ad6912107162108)] ?_
  decide +kernel

theorem step98572 : Forces 17 181 16 [1,3,8,0,0,14,6,0,13,9,0,10,15,0,5,2] [] Required := by
  refine priced 10001 [(159,p 0x42839a41cc4282d4356932620e2d062a88e41872083902),(476,p 0x42839a41cc366ad431692a520e25062268a41852082902),(317,p 0x42839a41cc366ad431692a520e25061e68a41852082902),(159,p 0x10738c96b5112107162108)] ?_
  decide +kernel

theorem step98573 : Forces 17 181 16 [1,3,8,0,0,14,6,0,13,9,0,10,0,15,5,2] [] Required := by
  refine collision 8 10 13 16 22 ?_
  decide +kernel

theorem step78778 : Forces 17 181 15 [1,3,8,0,0,14,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step98567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98568⟩, step98569⟩, True.intro⟩, True.intro⟩, step98570⟩, True.intro⟩, True.intro⟩, step98571⟩, True.intro⟩, step98572⟩, step98573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78779 : Forces 17 181 15 [1,3,8,0,0,0,6,14,13,9,0,10,0,0,5,2] [] Required := by
  refine priced 10002 [(762,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(190,p 0x2184d6b0c98b50b5a489e58a41842082102),(191,p 0x2184d6b0c98b50b5a489e58841842082102),(190,p 0x10b66b5864c5a889e58841842082102),(96,p 0x426b5a64b5a879a2108)] ?_
  decide +kernel

theorem step78780 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,9,14,10,0,0,5,2] [] Required := by
  refine priced 10003 [(128,p 0x86141ac20d5906a86b5264c41caa678e41872083902),(257,p 0x86141ac20d58e6a86b5264c41caa678e41872083902),(256,p 0x430a0d60d6ac6b545ca41c99e68a41852082902),(128,p 0x2184e6b06b5654a41c89e58a41852082902),(513,p 0x426b5a44841c7962108)] ?_
  decide +kernel

theorem step78781 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,9,0,10,14,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0x85073483986cd5a862d25ca41c9a268a41852082902),(555,p 0x85073483986cd5a862d254a41c99e68a41852082902),(556,p 0x1a294a)] ?_
  decide +kernel

theorem step78782 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,9,0,10,0,14,5,2] [] Required := by
  refine priced 9999 [(769,p 0x4283586cc5a862d254a41c89e58a41852082902),(769,p 0xd6b4c96b51121071e5922106),(770,p 0xd6b45ad644841c7962108),(1538,p 0x35ad16b5884207962108)] ?_
  decide +kernel

theorem step61907 : Forces 17 181 14 [1,3,8,0,0,0,6,0,13,9,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step78775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78776⟩, step78777⟩, step78778⟩, True.intro⟩, step78779⟩, True.intro⟩, True.intro⟩, step78780⟩, True.intro⟩, step78781⟩, step78782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61908 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,13,10,0,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x10c2835841ab20d51b64c41caa688e41872083902),(41,p 0x10c2835839ab1ad5195cb41c9a268a41852082902),(40,p 0x10c2835835ab1ad5195cb41c9a268a41852082902),(41,p 0x10c2835835ab1ad5195ca41c9a268a41852082902),(202,p 0x10c2835835ab1ad5195ca41c8a268a41852082902),(365,p 0x426b5a55121071e5922106),(162,p 0x109ad69544841c7962108)] ?_
  decide +kernel

theorem step61909 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,0,10,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab51954a41c9a268a41852082902)] ?_
  decide +kernel

theorem step61910 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,0,10,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step61911 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,9,0,0,10,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51964b41caa678c41862083102),(4,p 0x2141cd4309ab5195cb41caa278c41862083102),(12,p 0x2141cd42e9ab5195ca41c9a278c41852082902),(8,p 0x2141cd36c98b51754941c89e58841842082102),(4,p 0x41ce32c96b51544841c79a2108),(2,p 0x41ce325ad64c84206962108)] ?_
  decide +kernel

theorem step61912 : Forces 17 181 14 [1,3,8,13,0,0,6,0,0,9,0,0,10,0,5,2] [] Required := by
  refine priced 10000 [(128,p 0x10a0e6a184e5a8dae5a0e5511ca40e51872883942),(577,p 0x10a0e6a174d5a8cae520e4d11ca40c51852882942),(385,p 0x2141cd36c98b51754941c89e2948),(64,p 0x84e734db25ad455121071e294a),(128,p 0x16b5894a4318c)] ?_
  decide +kernel

end Pure17L181
