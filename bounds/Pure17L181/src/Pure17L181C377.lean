import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78943 : Forces 17 181 15 [1,3,8,0,0,0,6,13,0,10,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8c98940b49caa678c41862083102),(4,p 0x10c2835884d5a8c96940b49caa278c41862083102),(12,p 0x10c2835874d5a8c96940a49c9a278c41852082902),(8,p 0x10c26b5864c5a8b94940949c89e58841842082102),(4,p 0x84d6b4c96b50a4a479a2108),(2,p 0x2135ad16b5894a46962108)] ?_
  decide +kernel

theorem step78944 : Forces 17 181 15 [1,3,8,14,0,0,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad464b4a0524e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51525281e314a)] ?_
  decide +kernel

theorem step98917 : Forces 17 181 16 [1,3,8,0,14,0,6,13,0,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step98918 : Forces 17 181 16 [1,3,8,15,14,0,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a8c96940a49c99062873103186),(769,p 0x216cd6b0c96b51525281e318a)] ?_
  decide +kernel

theorem step124518 : Forces 17 181 17 [1,3,8,0,14,15,6,13,0,10,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step124519 : Forces 17 181 17 [1,3,8,16,14,15,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab519312816938a4984a4a),(4,p 0x10c2835884d5a8c96940b49c524c),(12,p 0x10c2835874d5a8c96940a49c4a4c),(8,p 0x86135ac3262d45ca4a04a4e),(4,p 0x426b5a64b5a85252),(2,p 0x109ad68b5ac4a52)] ?_
  decide +kernel

theorem step124520 : Forces 17 181 17 [1,3,8,0,14,15,6,13,16,10,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step124521 : Forces 17 181 17 [1,3,8,0,14,15,6,13,0,10,16,9,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step124522 : Forces 17 181 17 [1,3,8,0,14,15,6,13,0,10,0,9,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab519292814938949868a41852082902)] ?_
  decide +kernel

theorem step124523 : Forces 17 181 17 [1,3,8,0,14,15,6,13,0,10,0,9,0,16,5,2] [] Required := by
  refine collision 5 7 13 15 21 ?_
  decide +kernel

theorem step98919 : Forces 17 181 16 [1,3,8,0,14,15,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124520⟩, True.intro⟩, step124521⟩, True.intro⟩, step124522⟩, step124523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98920 : Forces 17 181 16 [1,3,8,0,14,0,6,13,15,10,0,9,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x218506b0d9ab50c5a45ad04c831478a41852082902),(1,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step124524 : Forces 17 181 17 [1,3,8,0,14,0,6,13,0,10,15,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step124525 : Forces 17 181 17 [1,3,8,16,14,0,6,13,0,10,15,9,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124526 : Forces 17 181 17 [1,3,8,0,14,16,6,13,0,10,15,9,0,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x218506b0835641aa366250312714930a49488e41872083902)] ?_
  decide +kernel

theorem step124527 : Forces 17 181 17 [1,3,8,0,14,0,6,13,16,10,15,9,0,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x86141ac20d58e6a86b5254a31488e41872083902),(571,p 0x430a0d60d6ac6b544c831468a41852082902)] ?_
  decide +kernel

theorem step124528 : Forces 17 181 17 [1,3,8,0,14,0,6,13,0,10,15,9,16,0,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step124529 : Forces 17 181 17 [1,3,8,0,14,0,6,13,0,10,15,9,0,16,5,2] [] Required := by
  refine priced 9998 [(476,p 0x10a0d60d6ac6b5464b4a0524e4c831468a41852082902),(476,p 0x84e6b06b565ca4a0524e44731458a41852082902),(1905,p 0x35ad1294873182108)] ?_
  decide +kernel

theorem step98921 : Forces 17 181 16 [1,3,8,0,14,0,6,13,0,10,15,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124525⟩, True.intro⟩, step124526⟩, True.intro⟩, True.intro⟩, step124527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124528⟩, step124529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98922 : Forces 17 181 16 [1,3,8,0,14,0,6,13,0,10,0,9,15,0,5,2] [] Required := by
  refine priced 10005 [(174,p 0x42839a41cc4282d46cc4a0624e5ca31488e41872083902),(348,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(435,p 0x42839a41cc366ad45ca4a0524e44831468a41852082902),(347,p 0x39ce16b5894a4318c)] ?_
  decide +kernel

theorem step98923 : Forces 17 181 16 [1,3,8,0,14,0,6,13,0,10,0,9,0,15,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step78945 : Forces 17 181 15 [1,3,8,0,14,0,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98918⟩, True.intro⟩, step98919⟩, True.intro⟩, True.intro⟩, step98920⟩, True.intro⟩, step98921⟩, True.intro⟩, step98922⟩, step98923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98924 : Forces 17 181 16 [1,3,8,0,0,14,6,13,0,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e29262678c41862083102),(4,p 0x86141ac426ad464b4a05a4e29262278c41862083102),(12,p 0x86141ac3a6ad464b4a0524e25262278c41852082902),(8,p 0x4309ad619316a2e525025271e58841842082102),(4,p 0x2135ad325ad429291a2108),(2,p 0x84d6b45ad62529162108)] ?_
  decide +kernel

theorem step98925 : Forces 17 181 16 [1,3,8,15,0,14,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x430a0d61d356a325a5029271293111ca40c51852882942),(769,p 0x85b35ac325ad45494a0314a)] ?_
  decide +kernel

theorem step98926 : Forces 17 181 16 [1,3,8,0,15,14,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine priced 10002 [(364,p 0x430a0d6213d6a366250312714930a49488e41872083902),(363,p 0x218506b0d9ab519292814938949868a41852082902),(546,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step98927 : Forces 17 181 16 [1,3,8,0,0,14,6,13,15,10,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(136,p 0x430a0d621396a1ab48c5a062ce2d662a88e41872083902),(680,p 0x10c283586cd5a862d22d682268a41852082902),(136,p 0x42e9ad619316a1e58841842082102),(136,p 0x42e9ad619316a1e48841842082102),(341,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step98928 : Forces 17 181 16 [1,3,8,0,0,14,6,13,0,10,15,9,0,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x430a0d6106ac83546cc4a0624e2d262a88e41872083902),(238,p 0x430a0d6106ac83546cc4a0624e29262688e41872083902),(357,p 0x42e9ad61525281a48841842082102),(357,p 0x10b66b582929162108),(120,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step98929 : Forces 17 181 16 [1,3,8,0,0,14,6,13,0,10,0,9,15,0,5,2] [] Required := by
  refine priced 9999 [(155,p 0x42839a41cc4282d46cc4a0624e2d262688e41872083902),(775,p 0x42839a41cc366ad464a4a0524e25262268a41852082902),(155,p 0x10738c96b50a4a45922106),(78,p 0x41ce325ad42529162108)] ?_
  decide +kernel

theorem step98930 : Forces 17 181 16 [1,3,8,0,0,14,6,13,0,10,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78946 : Forces 17 181 15 [1,3,8,0,0,14,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98925⟩, step98926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98927⟩, True.intro⟩, step98928⟩, True.intro⟩, step98929⟩, step98930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78947 : Forces 17 181 15 [1,3,8,0,0,0,6,13,14,10,0,9,0,0,5,2] [] Required := by
  refine priced 10001 [(588,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(196,p 0x430a0d61b356a18b48b5a09a258a41852082902),(589,p 0x10ba6b5864c5a889e58841842082102),(196,p 0x10b66b5864b5a87962108)] ?_
  decide +kernel

theorem step78948 : Forces 17 181 15 [1,3,8,0,0,0,6,13,0,10,14,9,0,0,5,2] [] Required := by
  refine priced 9997 [(263,p 0x86141ac20d58f6a8d98940c49caa688e41872083902),(526,p 0x86141ac1ad58d6a8c96940a49c9a268a41852082902),(264,p 0x426b5a25291e5922106),(263,p 0x109ad6894a47962108)] ?_
  decide +kernel

theorem step78949 : Forces 17 181 15 [1,3,8,0,0,0,6,13,0,10,0,9,14,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a8c94940a49c9a268a41852082902)] ?_
  decide +kernel

theorem step78950 : Forces 17 181 15 [1,3,8,0,0,0,6,13,0,10,0,9,0,14,5,2] [] Required := by
  refine collision 6 8 13 15 19 ?_
  decide +kernel

theorem step61978 : Forces 17 181 14 [1,3,8,0,0,0,6,13,0,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step78943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78944⟩, step78945⟩, step78946⟩, True.intro⟩, True.intro⟩, step78947⟩, True.intro⟩, step78948⟩, True.intro⟩, step78949⟩, step78950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78951 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,10,0,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step78952 : Forces 17 181 15 [1,3,8,14,0,0,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692e520e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51321071e314a)] ?_
  decide +kernel

theorem step98931 : Forces 17 181 16 [1,3,8,0,14,0,6,0,13,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step98932 : Forces 17 181 16 [1,3,8,15,14,0,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step124530 : Forces 17 181 17 [1,3,8,0,14,15,6,0,13,10,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step124531 : Forces 17 181 17 [1,3,8,16,14,15,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step124532 : Forces 17 181 17 [1,3,8,0,14,15,6,16,13,10,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step124533 : Forces 17 181 17 [1,3,8,0,14,15,6,0,13,10,16,9,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step124534 : Forces 17 181 17 [1,3,8,0,14,15,6,0,13,10,0,9,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step124535 : Forces 17 181 17 [1,3,8,0,14,15,6,0,13,10,0,9,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98933 : Forces 17 181 16 [1,3,8,0,14,15,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124532⟩, True.intro⟩, True.intro⟩, step124533⟩, True.intro⟩, step124534⟩, step124535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98934 : Forces 17 181 16 [1,3,8,0,14,0,6,15,13,10,0,9,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x218506b0d9ab50c5a45ad04c831478a41852082902),(1,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step124536 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,10,15,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124537 : Forces 17 181 17 [1,3,8,16,14,0,6,0,13,10,15,9,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124538 : Forces 17 181 17 [1,3,8,0,14,16,6,0,13,10,15,9,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step124539 : Forces 17 181 17 [1,3,8,0,14,0,6,16,13,10,15,9,0,0,5,2] [] Required := by
  refine priced 10003 [(331,p 0x86141ac20d58f6a86b5254a31488e41872083902),(413,p 0x430a0d60d6ac6b544c831468a41852082902),(82,p 0x2184e6b06b5644731458a41852082902)] ?_
  decide +kernel

theorem step124540 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,10,15,9,16,0,5,2] [] Required := by
  refine collision 9 11 11 13 25 ?_
  decide +kernel

theorem step124541 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,10,15,9,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98935 : Forces 17 181 16 [1,3,8,0,14,0,6,0,13,10,15,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124537⟩, True.intro⟩, step124538⟩, True.intro⟩, step124539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124540⟩, step124541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98936 : Forces 17 181 16 [1,3,8,0,14,0,6,0,13,10,0,9,15,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x42839a41cc366ad431692e520e4c831478c41852082902),(1,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(2,p 0x1ce70b5ac318c)] ?_
  decide +kernel

theorem step124542 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,10,0,9,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e54931478c41862083102),(4,p 0x2141ac426ad431692e5a0e54831478c41862083102),(12,p 0x2141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x2135ac3262d42d692a4a0e44731458841842082102),(4,p 0x1ad6992d6a22420e3c63142108),(2,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step124543 : Forces 17 181 17 [1,3,8,16,14,0,6,0,13,10,0,9,0,15,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835874d5a862d25ca41c99062873103186),(769,p 0x6cd6b0c96b51321071e318a)] ?_
  decide +kernel

theorem step124544 : Forces 17 181 17 [1,3,8,0,14,16,6,0,13,10,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124545 : Forces 17 181 17 [1,3,8,0,14,0,6,16,13,10,0,9,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step124546 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,10,16,9,0,15,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835835ab2a520e44731468a41852082902),(2,p 0xd6b489083873182108)] ?_
  decide +kernel

theorem step124547 : Forces 17 181 17 [1,3,8,0,14,0,6,0,13,10,0,9,16,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad431692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step98937 : Forces 17 181 16 [1,3,8,0,14,0,6,0,13,10,0,9,0,15,5,2] [] Required := by
  refine splitGap ?_ step124542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124543⟩, True.intro⟩, step124544⟩, True.intro⟩, step124545⟩, True.intro⟩, True.intro⟩, step124546⟩, True.intro⟩, step124547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78953 : Forces 17 181 15 [1,3,8,0,14,0,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98932⟩, True.intro⟩, step98933⟩, True.intro⟩, step98934⟩, True.intro⟩, True.intro⟩, step98935⟩, True.intro⟩, step98936⟩, step98937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98938 : Forces 17 181 16 [1,3,8,0,0,14,6,0,13,10,0,9,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step98939 : Forces 17 181 16 [1,3,8,15,0,14,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step124548 : Forces 17 181 17 [1,3,8,0,15,14,6,0,13,10,0,9,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step124549 : Forces 17 181 17 [1,3,8,16,15,14,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step124550 : Forces 17 181 17 [1,3,8,0,15,14,6,16,13,10,0,9,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step124551 : Forces 17 181 17 [1,3,8,0,15,14,6,0,13,10,16,9,0,0,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step124552 : Forces 17 181 17 [1,3,8,0,15,14,6,0,13,10,0,9,16,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141cd20e61b356a18b495290712830841468a41852082902)] ?_
  decide +kernel

theorem step124553 : Forces 17 181 17 [1,3,8,0,15,14,6,0,13,10,0,9,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98940 : Forces 17 181 16 [1,3,8,0,15,14,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step124548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124550⟩, True.intro⟩, True.intro⟩, step124551⟩, True.intro⟩, step124552⟩, step124553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98941 : Forces 17 181 16 [1,3,8,0,0,14,6,15,13,10,0,9,0,0,5,2] [] Required := by
  refine priced 10004 [(106,p 0x430a0d621396a1ab48c5a062ce2d662a88e41872083902),(106,p 0x10c283586cd5a862d22d682278a41852082902),(635,p 0x10c283586cd5a862d22d682268a41852082902),(211,p 0x85d35ac3262d42d691e58841842082102),(371,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step98942 : Forces 17 181 16 [1,3,8,0,0,14,6,0,13,10,15,9,0,0,5,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0d6106ac735435a932620e29062678e41872083902),(176,p 0x42d9ad61121071648841842082102),(877,p 0x42d9ad6112107162108)] ?_
  decide +kernel

theorem step98943 : Forces 17 181 16 [1,3,8,0,0,14,6,0,13,10,0,9,15,0,5,2] [] Required := by
  refine priced 10004 [(189,p 0x42839a41cc4272d43569325a0e29062678e41872083902),(566,p 0x42839a41cc366ad431692a520e25062268a41852082902),(188,p 0x42839a39cc3662d42d692a4a0e21061e58841842082102),(189,p 0x2141cd3662d42d692a4a0e21061e58841842082102),(189,p 0xb5ac294a)] ?_
  decide +kernel

theorem step98944 : Forces 17 181 16 [1,3,8,0,0,14,6,0,13,10,0,9,0,15,5,2] [] Required := by
  refine collision 5 7 13 15 20 ?_
  decide +kernel

theorem step78954 : Forces 17 181 15 [1,3,8,0,0,14,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step98938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98939⟩, step98940⟩, True.intro⟩, True.intro⟩, step98941⟩, True.intro⟩, True.intro⟩, step98942⟩, True.intro⟩, step98943⟩, step98944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78955 : Forces 17 181 15 [1,3,8,0,0,0,6,14,13,10,0,9,0,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x430a0d61b356a18b48b5a0aa268a41852082902),(312,p 0x430a0d61b316a18b48b5a09a268a41852082902),(313,p 0x2174d6b0c98b50b5a489e58841842082102),(313,p 0x739c2d6b1a294a)] ?_
  decide +kernel

theorem step78956 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,10,14,9,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step78957 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,10,0,9,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 23 ?_
  decide +kernel

theorem step78958 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,10,0,9,0,14,5,2] [] Required := by
  refine priced 9999 [(769,p 0x4283586cc5a862d254a41c89e58a41852082902),(769,p 0xd6b4c96b51121071e5922106),(770,p 0xd6b45ad644841c7962108),(1538,p 0x35ad16b5884207962108)] ?_
  decide +kernel

theorem step61979 : Forces 17 181 14 [1,3,8,0,0,0,6,0,13,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step78951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78952⟩, step78953⟩, step78954⟩, True.intro⟩, step78955⟩, True.intro⟩, True.intro⟩, step78956⟩, True.intro⟩, step78957⟩, step78958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61980 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,10,13,9,0,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x10c2835841ab20d51b64c41caa688e41872083902),(41,p 0x10c2835839ab1ad5195cb41c9a268a41852082902),(40,p 0x10c2835835ab1ad5195cb41c9a268a41852082902),(41,p 0x10c2835835ab1ad5195ca41c9a268a41852082902),(202,p 0x10c2835835ab1ad5195ca41c8a268a41852082902),(365,p 0x426b5a55121071e5922106),(162,p 0x109ad69544841c7962108)] ?_
  decide +kernel

theorem step61981 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,10,0,9,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10a0e690730d9ab51954a41c9a268a41852082902)] ?_
  decide +kernel

theorem step61982 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,10,0,9,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step61983 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,0,10,9,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x218506b083566d964b41caa678c41862083102),(4,p 0x218506b083566d95cb41caa278c41862083102),(12,p 0x218506b073566d95ca41c9a278c41852082902),(8,p 0x10c26b5865754941c89e58841842082102),(4,p 0x426b5a5d544841c79a2108),(2,p 0x109ad6954c84206962108)] ?_
  decide +kernel

theorem step61984 : Forces 17 181 14 [1,3,8,13,0,0,6,0,0,0,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835839ab36cae520e4d11ca40c51852882942),(769,p 0x42d9ad61755321071e314a)] ?_
  decide +kernel

theorem step61985 : Forces 17 181 14 [1,3,8,0,13,0,6,0,0,0,10,9,0,0,5,2] [] Required := by
  refine priced 10002 [(351,p 0x10c2835841ab3adb2620e54931478e41872083902),(175,p 0x10c2835841ab36cb25a0e4c831478c41862083102),(176,p 0x10c2835839ab36cae520e4c831468a41852082902),(351,p 0x84d6b4aa689083863182108),(175,p 0x2135ad2a99084063182108)] ?_
  decide +kernel

theorem step61986 : Forces 17 181 14 [1,3,8,0,0,13,6,0,0,0,10,9,0,0,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step61987 : Forces 17 181 14 [1,3,8,0,0,0,6,13,0,0,10,9,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step78959 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,0,10,9,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36629264b41caa678c41862083102),(4,p 0x10c2835841ab3662925cb41caa278c41862083102),(12,p 0x10c2835839ab3662925ca41c9a278c41852082902),(8,p 0x86135ac325a9254941c89e58841842082102),(4,p 0x2135ad2e529244841c79a2108),(2,p 0x2135ad14a5084206962108)] ?_
  decide +kernel

theorem step78960 : Forces 17 181 15 [1,3,8,14,0,0,6,0,13,0,10,9,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac1cd59b31492e520e4d11ca40c51852882942),(769,p 0x216cd6b0b94a49321071e314a)] ?_
  decide +kernel

theorem step78961 : Forces 17 181 15 [1,3,8,0,14,0,6,0,13,0,10,9,0,0,5,2] [] Required := by
  refine priced 10000 [(399,p 0x86141ac20d59d354932620e54931478e41872083902),(211,p 0x86141ac20d59b31492e5a0e4c831478c41852082902),(24,p 0x86141ac1cd59b31492e520e4c831468a41852082902),(70,p 0x86139ac1ad59931492a4a0e44731458a41852082902),(47,p 0x109ad68b52889083873182108),(470,p 0x109ad68a52889083863182108)] ?_
  decide +kernel

theorem step78962 : Forces 17 181 15 [1,3,8,0,0,14,6,0,13,0,10,9,0,0,5,2] [] Required := by
  refine priced 10004 [(261,p 0x86141ac20d59d354932620e2d062678e41872083902),(174,p 0x86141ac20d59b3549325a0e29062678e41872083902),(522,p 0x86135ac1ad5992d49264a0e21061e58841842082102),(260,p 0x2135ad14a5112107162108),(174,p 0x84d6b452942108162108),(87,p 0x1d35ad14a508420294a)] ?_
  decide +kernel

theorem step78963 : Forces 17 181 15 [1,3,8,0,0,0,6,14,13,0,10,9,0,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0x86141ac20d59d354918a40c51caa688e41872083902),(334,p 0x86141ac1cd59b314916a40a51c9a268a41852082902),(333,p 0x10b66b582d4a1e5922106),(667,p 0xf9ad68a5286962108)] ?_
  decide +kernel

theorem step78964 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,14,10,9,0,0,5,2] [] Required := by
  refine priced 10003 [(128,p 0x86141ac20d5906a86b5264c41caa678e41872083902),(257,p 0x86141ac20d58e6a86b5264c41caa678e41872083902),(256,p 0x430a0d60d6ac6b545ca41c99e68a41852082902),(128,p 0x2184e6b06b5654a41c89e58a41852082902),(513,p 0x426b5a44841c7962108)] ?_
  decide +kernel

theorem step78965 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,0,10,9,14,0,5,2] [] Required := by
  refine priced 68 [(1,p 0x850734839841cb366a9264b41caa678e41872083902),(1,p 0x850734839841cb366a9264b41caa678e41862083102),(2,p 0x850734839839cb3662925ca41c9a268a41852082902),(4,p 0x2141cd325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step78966 : Forces 17 181 15 [1,3,8,0,0,0,6,0,13,0,10,9,0,14,5,2] [] Required := by
  refine collision 10 12 13 15 19 ?_
  decide +kernel

theorem step61988 : Forces 17 181 14 [1,3,8,0,0,0,6,0,13,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step78959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78960⟩, step78961⟩, step78962⟩, True.intro⟩, step78963⟩, True.intro⟩, step78964⟩, True.intro⟩, True.intro⟩, step78965⟩, step78966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61989 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,13,10,9,0,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x10c2835841ab20d51b64c41caa688e41872083902),(41,p 0x10c2835839ab1ad5195cb41c9a268a41852082902),(40,p 0x10c2835835ab1ad5195cb41c9a268a41852082902),(41,p 0x10c2835835ab1ad5195ca41c9a268a41852082902),(202,p 0x10c2835835ab1ad5195ca41c8a268a41852082902),(365,p 0x426b5a55121071e5922106),(162,p 0x109ad69544841c7962108)] ?_
  decide +kernel

theorem step61990 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,0,10,9,13,0,5,2] [] Required := by
  refine priced 10005 [(75,p 0x10a0e690730839685b64c41caa688e41872083902),(74,p 0x10a0e690730839675b64c41caa688e41872083902),(75,p 0x10a0e690730839675b64c41caa678e41872083902),(448,p 0x10a0e69073083966d95cb41c9a278c41852082902),(224,p 0x42839a6574c941c89e58841842082102),(223,p 0x739c55344841c7962108)] ?_
  decide +kernel

theorem step61991 : Forces 17 181 14 [1,3,8,0,0,0,6,0,0,0,10,9,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6954c84206962108)] ?_
  decide +kernel

theorem step39448 : Forces 17 181 13 [1,3,8,0,0,0,6,0,0,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step61983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61984⟩, step61985⟩, step61986⟩, True.intro⟩, step61987⟩, step61988⟩, step61989⟩, True.intro⟩, True.intro⟩, step61990⟩, step61991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20237 : Forces 17 181 12 [1,3,8,0,0,0,6,0,0,0,10,9,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39448
  decide +kernel

theorem step8410 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,0,10,9,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step20237
  decide +kernel

theorem step8411 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,0,0,9,10,0,5,2] [] Required := by
  refine priced 10002 [(769,p 0x2141cd20e61d6d95ca41c9a278c41852082902),(86,p 0x2141cd20e61d6d954a41c9a268a41852082902),(85,p 0x2141cd20e61b6d754a41c9a258841842082102),(86,p 0x2141cd1ce61b6554c941c89e48841842082102),(85,p 0x739c5d54d121071e294a),(171,p 0x5d54c8420318c),(86,p 0x175494a4318c),(170,p 0x5ca528318c)] ?_
  decide +kernel

theorem step8412 : Forces 17 181 11 [1,3,8,0,0,0,6,0,0,0,0,9,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a5d54c84206962108)] ?_
  decide +kernel

end Pure17L181
