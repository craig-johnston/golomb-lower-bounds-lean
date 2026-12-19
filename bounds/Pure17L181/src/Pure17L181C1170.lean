import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step91650 : Forces 17 181 15 [1,6,4,0,0,0,8,0,13,9,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41caa678c41862083102),(4,p 0x10c2835884d5a862d25cb41caa278c41862083102),(12,p 0x10c2835874d5a862d25ca41c9a278c41852082902),(8,p 0x10c26b5864c5a85ad254941c89e58841842082102),(4,p 0x2135ad325ad444841c79a2108),(2,p 0x2135ad16b5884206962108)] ?_
  decide +kernel

theorem step91651 : Forces 17 181 15 [1,6,4,14,0,0,8,0,13,9,0,12,0,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692e520e4d11ca40c51852882942),(769,p 0x216cd6b0c96b51321071e314a)] ?_
  decide +kernel

theorem step115933 : Forces 17 181 16 [1,6,4,0,14,0,8,0,13,9,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step115934 : Forces 17 181 16 [1,6,4,15,14,0,8,0,13,9,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d072a498a1cc40c61863083182),(4,p 0x430a0d621356a18b4972d072a418a1cc40c61863083182),(12,p 0x10c2835874d5a862d25ca41c99062873103186),(8,p 0x4309ad619316a16b495250722398a),(4,p 0x84d6b4c96b51121071e318a),(2,p 0x2135ad16b588420318c)] ?_
  decide +kernel

theorem step147053 : Forces 17 181 17 [1,6,4,0,14,15,8,0,13,9,0,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step147054 : Forces 17 181 17 [1,6,4,16,14,15,8,0,13,9,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4c96838a4184a0a),(4,p 0x218506b109ab50c5a4b96838a418420a),(12,p 0x218506b0e9ab50c5a4b948389418420a),(8,p 0x10c26b5864c5a85ad254941c420c),(4,p 0x109ad6992d6a22420e),(2,p 0x109ad68b5ac4210)] ?_
  decide +kernel

theorem step147055 : Forces 17 181 17 [1,6,4,0,14,15,8,16,13,9,0,12,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step147056 : Forces 17 181 17 [1,6,4,0,14,15,8,0,13,9,16,12,0,0,3,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step147057 : Forces 17 181 17 [1,6,4,0,14,15,8,0,13,9,0,12,16,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x2141cd20e61b356a18b495290712830841468c41852082902),(1,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step147058 : Forces 17 181 17 [1,6,4,0,14,15,8,0,13,9,0,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step115935 : Forces 17 181 16 [1,6,4,0,14,15,8,0,13,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147055⟩, True.intro⟩, True.intro⟩, step147056⟩, True.intro⟩, step147057⟩, step147058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115936 : Forces 17 181 16 [1,6,4,0,14,0,8,15,13,9,0,12,0,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(666,p 0x10c26b5864c5a85ad244731458a41842082102)] ?_
  decide +kernel

theorem step147059 : Forces 17 181 17 [1,6,4,0,14,0,8,0,13,9,15,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step147060 : Forces 17 181 17 [1,6,4,16,14,0,8,0,13,9,15,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step147061 : Forces 17 181 17 [1,6,4,0,14,16,8,0,13,9,15,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step147062 : Forces 17 181 17 [1,6,4,0,14,0,8,16,13,9,15,12,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step147063 : Forces 17 181 17 [1,6,4,0,14,0,8,0,13,9,15,12,16,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x42839a41cc2e520e4c831468c41852082902),(172,p 0x42839a41cc2a520e44731468a41852082902),(345,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step147064 : Forces 17 181 17 [1,6,4,0,14,0,8,0,13,9,15,12,0,16,3,2] [] Required := by
  refine priced 10 [(1,p 0x42735835ab2a4a0e44731458a41852082902),(1,p 0xd6b4890838f18c5122106),(2,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step115937 : Forces 17 181 16 [1,6,4,0,14,0,8,0,13,9,15,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147060⟩, True.intro⟩, step147061⟩, True.intro⟩, step147062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147063⟩, step147064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115938 : Forces 17 181 16 [1,6,4,0,14,0,8,0,13,9,0,12,15,0,3,2] [] Required := by
  refine priced 10002 [(426,p 0x42839a41cc366ad431692e520e4c831468c41852082902),(212,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(426,p 0x42839a41cc366ad431692a520e44831468a41852082902),(213,p 0x3dce16b588420318c),(638,p 0xb5ac318c)] ?_
  decide +kernel

theorem step115939 : Forces 17 181 16 [1,6,4,0,14,0,8,0,13,9,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step91652 : Forces 17 181 15 [1,6,4,0,14,0,8,0,13,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115934⟩, True.intro⟩, step115935⟩, True.intro⟩, step115936⟩, True.intro⟩, True.intro⟩, step115937⟩, True.intro⟩, step115938⟩, step115939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91653 : Forces 17 181 15 [1,6,4,0,0,14,8,0,13,9,0,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step91654 : Forces 17 181 15 [1,6,4,0,0,0,8,14,13,9,0,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step115940 : Forces 17 181 16 [1,6,4,0,0,0,8,0,13,9,14,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464b41caa678c41862083102),(4,p 0x430a0d6106ac6b545cb41caa278c41862083102),(12,p 0x430a0d60e6ac6b545ca41c9a278c41852082902),(8,p 0x10c26b5854941c89e58841842082102),(4,p 0x426b5a44841c79a2108),(2,p 0x109ad6884206962108)] ?_
  decide +kernel

theorem step115941 : Forces 17 181 16 [1,6,4,15,0,0,8,0,13,9,14,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 26 ?_
  decide +kernel

theorem step115942 : Forces 17 181 16 [1,6,4,0,15,0,8,0,13,9,14,12,0,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x218506b06b5635aa2e520e4c831468c41852082902),(154,p 0x218506b06b5635aa2a520e44731468a41852082902),(462,p 0x2135ad22420e1cc6122106),(307,p 0xe9ad688420318c)] ?_
  decide +kernel

theorem step115943 : Forces 17 181 16 [1,6,4,0,0,15,8,0,13,9,14,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step115944 : Forces 17 181 16 [1,6,4,0,0,0,8,15,13,9,14,12,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step115945 : Forces 17 181 16 [1,6,4,0,0,0,8,0,13,9,14,12,15,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x2141cd20e61072c7b9464c41caa678e41872083902),(2,p 0x85073483985ca41c9a268a41852082902),(2,p 0x850734839854a41c89e58a41852082902),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step115946 : Forces 17 181 16 [1,6,4,0,0,0,8,0,13,9,14,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884206962108)] ?_
  decide +kernel

theorem step91655 : Forces 17 181 15 [1,6,4,0,0,0,8,0,13,9,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115941⟩, step115942⟩, step115943⟩, True.intro⟩, step115944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115945⟩, step115946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91656 : Forces 17 181 15 [1,6,4,0,0,0,8,0,13,9,0,12,14,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x85073483986cd5a862d25ca41c99e68a41852082902)] ?_
  decide +kernel

theorem step91657 : Forces 17 181 15 [1,6,4,0,0,0,8,0,13,9,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884206962108)] ?_
  decide +kernel

theorem step72067 : Forces 17 181 14 [1,6,4,0,0,0,8,0,13,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step91650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91651⟩, step91652⟩, step91653⟩, True.intro⟩, step91654⟩, True.intro⟩, True.intro⟩, step91655⟩, True.intro⟩, step91656⟩, step91657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91658 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,9,13,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad51964b41caa678c41862083102),(4,p 0x10c2835841ab1ad5195cb41caa278c41862083102),(12,p 0x10c2835839ab1ad5195ca41c9a278c41852082902),(8,p 0x4309ad61754941c89e58841842082102),(4,p 0x109ad69544841c79a2108),(2,p 0x426b5a4c84206962108)] ?_
  decide +kernel

theorem step91659 : Forces 17 181 15 [1,6,4,14,0,0,8,0,0,9,13,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 25 ?_
  decide +kernel

theorem step115947 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,9,13,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step115948 : Forces 17 181 16 [1,6,4,15,14,0,8,0,0,9,13,12,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 25 ?_
  decide +kernel

theorem step115949 : Forces 17 181 16 [1,6,4,0,14,15,8,0,0,9,13,12,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x430a0d6106ac83546d9310714830941488e41872083902),(527,p 0x426b5a5512107122106),(526,p 0x1d35ad264210)] ?_
  decide +kernel

theorem step147065 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,9,13,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step147066 : Forces 17 181 17 [1,6,4,16,14,0,8,15,0,9,13,12,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 34 ?_
  decide +kernel

theorem step168965 : Forces 17 181 18 [1,6,4,0,14,16,8,15,0,9,13,12,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa3262502d2714930949478c41862083102),(4,p 0x10c2835841ab1ad5192d2816938a49878c41862083102),(12,p 0x10c2835839ab1ad5192d2814938949878c41852082902),(8,p 0x2184d6b0b94940949c58841842082102),(4,p 0x109ad68a4a42108),(2,p 0x109ad6894a42108)] ?_
  decide +kernel

theorem step168966 : Forces 17 181 18 [1,6,4,17,14,16,8,15,0,9,13,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad519312816938a4984a4a),(4,p 0x86141ac20d58d6a8c96940b49c524c),(12,p 0x86141ac1cd58d6a8c96940a49c4a4c),(8,p 0x10c26b585ca4a04a4e),(4,p 0x84d6b45252),(2,p 0x84d6b44a52)] ?_
  decide +kernel

theorem step168967 : Forces 17 181 18 [1,6,4,0,14,16,8,15,17,9,13,12,0,0,3,2] [] Required := by
  refine collision 5 8 8 11 39 ?_
  decide +kernel

theorem step176319 : Forces 17 181 19 [1,6,4,0,14,16,8,15,0,9,13,12,17,0,3,2] [18] Required := by
  refine priced 282 [(4,p 0x850734839841cb3262502d2714930949478c41862083102),(4,p 0x42839a41cc20e5992d2816938a49878c41862083102),(12,p 0x42839a41cc1ce5992d2814938949878c41852082902),(8,p 0x850734b94940949c58841842082102),(4,p 0x20e70a4a42108),(2,p 0x20e7094a42108)] ?_
  decide +kernel

theorem step176320 : Forces 17 181 19 [1,6,4,18,14,16,8,15,0,9,13,12,17,0,3,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step176321 : Forces 17 181 19 [1,6,4,0,14,16,8,15,18,9,13,12,17,0,3,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step176322 : Forces 17 181 19 [1,6,4,0,14,16,8,15,0,9,13,12,17,18,3,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step168968 : Forces 17 181 18 [1,6,4,0,14,16,8,15,0,9,13,12,17,0,3,2] [] Required := by
  refine splitGap ?_ step176319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168969 : Forces 17 181 18 [1,6,4,0,14,16,8,15,0,9,13,12,0,17,3,2] [] Required := by
  refine collision 9 11 13 16 22 ?_
  decide +kernel

theorem step147067 : Forces 17 181 17 [1,6,4,0,14,16,8,15,0,9,13,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step168965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168968⟩, step168969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147068 : Forces 17 181 17 [1,6,4,0,14,0,8,15,16,9,13,12,0,0,3,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step147069 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,9,13,12,16,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x850734839864b4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step147070 : Forces 17 181 17 [1,6,4,0,14,0,8,15,0,9,13,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step115950 : Forces 17 181 16 [1,6,4,0,14,0,8,15,0,9,13,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147066⟩, True.intro⟩, step147067⟩, True.intro⟩, True.intro⟩, step147068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147069⟩, step147070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147071 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,9,13,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step147072 : Forces 17 181 17 [1,6,4,16,14,0,8,0,15,9,13,12,0,0,3,2] [] Required := by
  refine collision 2 5 9 12 34 ?_
  decide +kernel

theorem step147073 : Forces 17 181 17 [1,6,4,0,14,16,8,0,15,9,13,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step147074 : Forces 17 181 17 [1,6,4,0,14,0,8,16,15,9,13,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step147075 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,9,13,12,16,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x42839a41cc2e520e4c831468c41852082902),(172,p 0x42839a41cc2a520e44731468a41852082902),(345,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step147076 : Forces 17 181 17 [1,6,4,0,14,0,8,0,15,9,13,12,0,16,3,2] [] Required := by
  refine priced 10 [(1,p 0x42735835ab2a4a0e44731458a41852082902),(1,p 0xd6b4890838f18c5122106),(2,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step115951 : Forces 17 181 16 [1,6,4,0,14,0,8,0,15,9,13,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step147071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147072⟩, True.intro⟩, step147073⟩, True.intro⟩, step147074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147075⟩, step147076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115952 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,9,13,12,15,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x42839a41cc20e590728db25a0e54931478e41872083902),(714,p 0x850734baa4a0e44731458a41842082102),(358,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step115953 : Forces 17 181 16 [1,6,4,0,14,0,8,0,0,9,13,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step91660 : Forces 17 181 15 [1,6,4,0,14,0,8,0,0,9,13,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115948⟩, True.intro⟩, step115949⟩, True.intro⟩, step115950⟩, step115951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115952⟩, step115953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91661 : Forces 17 181 15 [1,6,4,0,0,14,8,0,0,9,13,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step91662 : Forces 17 181 15 [1,6,4,0,0,0,8,14,0,9,13,12,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step91663 : Forces 17 181 15 [1,6,4,0,0,0,8,0,14,9,13,12,0,0,3,2] [] Required := by
  refine priced 10004 [(290,p 0x86141ac20d5906a86b5264c41caa678e41872083902),(290,p 0x430a0d60d6ac6b545ca41c9a268c41852082902),(145,p 0x430a0d60d6ac6b545ca41c9a268a41852082902),(579,p 0x109ad69121071e5922106),(145,p 0x6b5a21081a294a)] ?_
  decide +kernel

theorem step91664 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,9,13,12,14,0,3,2] [] Required := by
  refine priced 9997 [(357,p 0x850734839841cb20e51b64b41caa678e41872083902),(357,p 0x2141cd1ce61754941c89e58a41842082102),(357,p 0x10a0e69754941c89e58a41842082102),(358,p 0x1321081a294a)] ?_
  decide +kernel

theorem step91665 : Forces 17 181 15 [1,6,4,0,0,0,8,0,0,9,13,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c84206962108)] ?_
  decide +kernel

theorem step72068 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,9,13,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step91658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91659⟩, step91660⟩, step91661⟩, True.intro⟩, step91662⟩, step91663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91664⟩, step91665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72069 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,9,0,12,13,0,3,2] [] Required := by
  refine priced 10003 [(109,p 0x10a0e6907310a0b51b64b41caa678e41872083902),(434,p 0x10a0e690730d9ab5195ca41c9a268c41852082902),(327,p 0x10a0e690730d9ab51754a41c89e58a41852082902),(217,p 0x10a0e68e730d98b51754941c89e58a41842082102),(435,p 0x16b59321081a294a),(108,p 0x16b588420318c)] ?_
  decide +kernel

theorem step72070 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,9,0,12,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84206962108)] ?_
  decide +kernel

theorem step72071 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,9,0,0,12,0,3,2] [13] Required := by
  refine priced 282 [(4,p 0x2141cd4309ab51964b41caa678c41862083102),(4,p 0x2141cd4309ab5195cb41caa278c41862083102),(12,p 0x2141cd42e9ab5195ca41c9a278c41852082902),(8,p 0x2141cd36c98b51754941c89e58841842082102),(4,p 0x41ce32c96b51544841c79a2108),(2,p 0x41ce325ad64c84206962108)] ?_
  decide +kernel

theorem step72072 : Forces 17 181 14 [1,6,4,13,0,0,8,0,0,9,0,0,12,0,3,2] [] Required := by
  refine priced 10002 [(85,p 0x10a0e6a18505a8db25a0e5d51ca40e51872883942),(129,p 0x10a0e6a184e5a8db25a0e5511ca40e51862883142),(42,p 0x10a0e6a174d5a8cae520e4d11ca40c51862883142),(428,p 0x10a0e6a16cd5a8cae520e4d118a40c51852882942),(256,p 0x42839a6d9316a2ea9083913c52902946),(43,p 0x84e734db262d4555210722314a),(299,p 0x10738cae5ad455121071e294a),(171,p 0xe738631821081a294a)] ?_
  decide +kernel

theorem step72073 : Forces 17 181 14 [1,6,4,0,13,0,8,0,0,9,0,0,12,0,3,2] [] Required := by
  refine priced 10001 [(278,p 0x10a0e6a174d5a8cae520e4c831478e41862083102),(555,p 0x10a0e69d6cc5a8baa4a0e44731458a41852082902),(278,p 0x10a0e69b6cc5a8baa4a0e44731458a41842082102),(1667,p 0x39ce325ad64c8420318c),(555,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step91666 : Forces 17 181 15 [1,6,4,0,0,13,8,0,0,9,0,0,12,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a8cb25a0e29062678c41862083102),(4,p 0x10a0e6a184d5a8cae5a0e29062278c41862083102),(12,p 0x10a0e6a174d5a8cae520e25062278c41852082902),(8,p 0x10a0e69b64c5a8baa4a0e21061e58841842082102),(4,p 0x10738cb25ad455121071a2108),(2,p 0x10738c96b5932108162108)] ?_
  decide +kernel

theorem step91667 : Forces 17 181 15 [1,6,4,14,0,13,8,0,0,9,0,0,12,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x8507350c272d46d92d0714831320a41051872883942),(114,p 0x8507350c26ad46d92d071483131ca40e51872883942),(18,p 0x8507350c26ad46592d071483131ca40e51872883942),(246,p 0x8507350ba6ad4657290714831118a40c51862883142),(13,p 0x8507350ba6ad4657290712831118a40c51852882942),(42,p 0x850734eb662d45d7250710830f18a40a51852882942),(464,p 0x2141cd3ad98b51754941c420c3c52902946),(41,p 0x2141cd36d98b51754941c420c3c52902946),(5,p 0x109ce69b64c5a8aa6420e3452902946),(36,p 0x20e71b64c5a8aa6420e3452902946),(5,p 0x20e71b64b5a8aa6420e3452902946),(39,p 0x20e71964b5a8aa6420e3452902946),(4,p 0x41ce32c96b5154c841c314a),(41,p 0x41ce32c96b5154c841c294a),(91,p 0x41ce32c96b51344841c294a),(5,p 0x10738c98b59344841c294a),(986,p 0x39ce325ad64c8420294a),(135,p 0x1ce7192d6b264210)] ?_
  decide +kernel

theorem step91668 : Forces 17 181 15 [1,6,4,0,14,13,8,0,0,9,0,0,12,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x8507350c272d46d72d0714830941478e41872083902),(263,p 0x8507350b66ad45d5290712830841468c41852082902),(527,p 0x42839a6db316a2ea92838841858a41842082102),(1052,p 0x1ce7192d6b264210)] ?_
  decide +kernel

theorem step91669 : Forces 17 181 15 [1,6,4,0,0,13,8,14,0,9,0,0,12,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x8507350b66ad464b4a0524e25262268c41852082902),(271,p 0x8507350b66ad45ca4a0524e25262268a41852082902),(810,p 0x42839a6db316a2e525025271e58a41842082102),(271,p 0xe738c96b5894a4294a),(540,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step91670 : Forces 17 181 15 [1,6,4,0,0,13,8,0,14,9,0,0,12,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x8507350b66ad431692e520e25062268c41852082902),(454,p 0x850734eb662d42d692a4a0e21061e58a41842082102),(455,p 0x850734db262d42d692a4a0e21061e58a41842082102),(909,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step91671 : Forces 17 181 15 [1,6,4,0,0,13,8,0,0,9,14,0,12,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0x8507350a0c590628db25a0e29062688e41872083902),(857,p 0x850734d9ac58c628baa4a0e21061e58a41842082102),(571,p 0xe73863184c8420294a)] ?_
  decide +kernel

theorem step91672 : Forces 17 181 15 [1,6,4,0,0,13,8,0,0,9,0,14,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x85073483986cd5a8caa520e25062268c41852082902),(1,p 0x85073473986cc5a8baa4a0e21061e58a41842082102),(1,p 0x5ad64c8420294a)] ?_
  decide +kernel

theorem step91673 : Forces 17 181 15 [1,6,4,0,0,13,8,0,0,9,0,0,12,14,3,2] [] Required := by
  refine priced 10000 [(18,p 0x2184e5a8db25a0e29062689041872083902),(114,p 0x2184d5a8db25a0e29062678e41872083902),(18,p 0x2184d5a8cb25a0e29062678e41872083902),(246,p 0x2174d5a8cae520e29062268c41862083102),(13,p 0x2174d5a8cae520e25062268c41852082902),(42,p 0x1d6cc5a8bae4a0e21061e68a41852082902),(464,p 0x1d6cc5a8baa4a0e21061e58a41842082102),(41,p 0x1b6cc5a8baa4a0e21061e58a41842082102),(41,p 0xdb262d455321071a58a41842082102),(5,p 0xdb25ad455321071a58a41842082102),(39,p 0xcb25ad455321071a58a41842082102),(4,p 0xcb25ad455321071a48841842082102),(41,p 0xcb25ad455321071648841842082102),(91,p 0xcb25ad44d121071648841842082102),(5,p 0x3262d64d121071648841842082102),(986,p 0x325ad64c8420294a),(135,p 0x192d6b264210)] ?_
  decide +kernel

theorem step72074 : Forces 17 181 14 [1,6,4,0,0,13,8,0,0,9,0,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step91666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91667⟩, step91668⟩, True.intro⟩, True.intro⟩, step91669⟩, step91670⟩, True.intro⟩, step91671⟩, step91672⟩, True.intro⟩, step91673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72075 : Forces 17 181 14 [1,6,4,0,0,0,8,13,0,9,0,0,12,0,3,2] [] Required := by
  refine priced 10000 [(769,p 0x10a0e6a16cd5a8b96940a49c9a268a41852082902),(96,p 0x10a0e69d6cc5a8b94940a49c89e58a41852082902),(97,p 0x10a0e69d6cc5a8b94940a49c89e58a41842082102),(288,p 0x10a0e69b6cc5a8b94940949c89e58a41842082102),(481,p 0x192d6b1a294a),(481,p 0xb5ac318c)] ?_
  decide +kernel

theorem step72076 : Forces 17 181 14 [1,6,4,0,0,0,8,0,13,9,0,0,12,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x10a0e6a16cd5a862d25ca41c9a268c41852082902),(278,p 0x10a0e6a16cc5a862d254a41c99e68a41852082902),(555,p 0x10a0e69b6cc5a85ad254941c89e58a41842082102),(278,p 0x10a0e69b64c5a85ad254941c89e58841842082102),(833,p 0x192d6b1a294a)] ?_
  decide +kernel

theorem step72077 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,9,13,0,12,0,3,2] [] Required := by
  refine priced 10005 [(213,p 0x10a0e6a1418b20c51b64b41caa688e41872083902),(425,p 0x10a0e69d358b18c51754941c89e58a41842082102),(639,p 0x10a0e69b358b18c51754941c89e58a41842082102),(425,p 0x18c61321081a294a)] ?_
  decide +kernel

theorem step72078 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,9,0,13,12,0,3,2] [] Required := by
  refine priced 10003 [(109,p 0x10a0e6907310a0b51b64b41caa678e41872083902),(434,p 0x10a0e690730d9ab5195ca41c9a268c41852082902),(327,p 0x10a0e690730d9ab51754a41c89e58a41852082902),(217,p 0x10a0e68e730d98b51754941c89e58a41842082102),(435,p 0x16b59321081a294a),(108,p 0x16b588420318c)] ?_
  decide +kernel

theorem step72079 : Forces 17 181 14 [1,6,4,0,0,0,8,0,0,9,0,0,12,13,3,2] [] Required := by
  refine priced 10000 [(18,p 0x4309cb51b64b41caa689041872083902),(114,p 0x4309ab51b64b41caa678e41872083902),(18,p 0x4309ab51964b41caa678e41872083902),(246,p 0x42e9ab5195ca41caa268c41862083102),(13,p 0x42e9ab5195ca41c9a268c41852082902),(42,p 0x3ad98b5175c941c89e68a41852082902),(464,p 0x3ad98b51754941c89e58a41842082102),(41,p 0x36d98b51754941c89e58a41842082102),(41,p 0x36c98b5154c841c79a58a41842082102),(5,p 0x36c96b5154c841c79a58a41842082102),(39,p 0x32c96b5154c841c79a58a41842082102),(4,p 0x32c96b5154c841c79a48841842082102),(41,p 0x32c96b5154c841c79648841842082102),(91,p 0x32c96b51344841c69648841842082102),(5,p 0xc98b59344841c69648841842082102),(986,p 0xc96b59321081a294a),(135,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step54013 : Forces 17 181 13 [1,6,4,0,0,0,8,0,0,9,0,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step72071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72072⟩, step72073⟩, step72074⟩, True.intro⟩, step72075⟩, step72076⟩, True.intro⟩, step72077⟩, step72078⟩, True.intro⟩, step72079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54014 : Forces 17 181 13 [1,6,4,0,0,0,8,0,0,9,0,0,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0xdb25ad64c84206962108)] ?_
  decide +kernel

end Pure17L181
