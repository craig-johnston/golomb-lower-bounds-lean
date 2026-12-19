import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step91626 : Forces 17 181 15 [1,6,4,0,13,0,8,0,0,9,0,12,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a8cb25a0e54931478c41862083102),(4,p 0x10c2835884d5a8cae5a0e54831478c41862083102),(12,p 0x10c2835874d5a8cae520e4c831478c41852082902),(8,p 0x10c26b5864c5a8baa4a0e44731458841842082102),(4,p 0x426b5a64b5a8aa2420e3c63142108),(2,p 0x109ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step91627 : Forces 17 181 15 [1,6,4,14,13,0,8,0,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d072a498a1cc40c61863083182),(4,p 0x86141ac426ad46572d072a418a1cc40c61863083182),(12,p 0x218506b0e9ab5195ca41c99062873103186),(8,p 0x86135ac3262d45d5250722398a),(4,p 0x2135ad325ad455121071e318a),(2,p 0x84d6b45ad64c8420318c)] ?_
  decide +kernel

theorem step115863 : Forces 17 181 16 [1,6,4,0,13,14,8,0,0,9,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad46592d0714830941478c41862083102),(4,p 0x86141ac426ad46572d0714830841478c41862083102),(12,p 0x86141ac3a6ad4657290712830841478c41852082902),(8,p 0x4309ad619316a2ea92838841858841842082102),(4,p 0x84d6b4c96b51544841c2108),(2,p 0x84d6b45ad64c84202108)] ?_
  decide +kernel

theorem step115864 : Forces 17 181 16 [1,6,4,15,13,14,8,0,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32c96838a4184a0a),(4,p 0x430a0d621356a32b96838a418420a),(12,p 0x430a0d61d356a32b948389418420a),(8,p 0x2184d6b0c98b51754941c420c),(4,p 0x426b5a64b5a8aa2420e),(2,p 0x426b5a2d6b264210)] ?_
  decide +kernel

theorem step146933 : Forces 17 181 17 [1,6,4,0,13,14,8,15,0,9,0,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step146934 : Forces 17 181 17 [1,6,4,16,13,14,8,15,0,9,0,12,0,0,3,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step146935 : Forces 17 181 17 [1,6,4,0,13,14,8,15,16,9,0,12,0,0,3,2] [] Required := by
  refine priced 9998 [(714,p 0x430a0d61b356a18b48b5a078e41862083102),(2857,p 0x74d6b45ad6),(715,p 0xe7385ad6)] ?_
  decide +kernel

theorem step146936 : Forces 17 181 17 [1,6,4,0,13,14,8,15,0,9,16,12,0,0,3,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step146937 : Forces 17 181 17 [1,6,4,0,13,14,8,15,0,9,0,12,16,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x10a0e690730d9ab519292814938949868c41852082902),(1,p 0x1ce70b5ac4a52)] ?_
  decide +kernel

theorem step146938 : Forces 17 181 17 [1,6,4,0,13,14,8,15,0,9,0,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step115865 : Forces 17 181 16 [1,6,4,0,13,14,8,15,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step146933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146935⟩, True.intro⟩, step146936⟩, True.intro⟩, step146937⟩, step146938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146939 : Forces 17 181 17 [1,6,4,0,13,14,8,0,15,9,0,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d0714830941478c41862083102),(4,p 0x430a0d621356a18b4972d0714830841478c41862083102),(12,p 0x430a0d61d356a18b497290712830841478c41852082902),(8,p 0x2184d6b0c98b50b5a4a92838841858841842082102),(4,p 0x2135ad325ad444841c2108),(2,p 0x2135ad16b5884202108)] ?_
  decide +kernel

theorem step146940 : Forces 17 181 17 [1,6,4,16,13,14,8,0,15,9,0,12,0,0,3,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step146941 : Forces 17 181 17 [1,6,4,0,13,14,8,16,15,9,0,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step168880 : Forces 17 181 18 [1,6,4,0,13,14,8,0,15,9,16,12,0,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad5192d0714830941478c41862083102),(4,p 0x10c2835841ab1ad5172d0714830841478c41862083102),(12,p 0x10c2835839ab1ad517290712830841478c41852082902),(8,p 0x2184d6b0a92838841858841842082102),(4,p 0x426b5a44841c2108),(2,p 0x109ad6884202108)] ?_
  decide +kernel

theorem step168881 : Forces 17 181 18 [1,6,4,17,13,14,8,0,15,9,16,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step168882 : Forces 17 181 18 [1,6,4,0,13,14,8,17,15,9,16,12,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step168883 : Forces 17 181 18 [1,6,4,0,13,14,8,0,15,9,16,12,17,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x850734839841cb1ce5192d0714830941478e41872083902),(2,p 0xe7384210)] ?_
  decide +kernel

theorem step168884 : Forces 17 181 18 [1,6,4,0,13,14,8,0,15,9,16,12,0,17,3,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step146942 : Forces 17 181 17 [1,6,4,0,13,14,8,0,15,9,16,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step168880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168883⟩, step168884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146943 : Forces 17 181 17 [1,6,4,0,13,14,8,0,15,9,0,12,16,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x2141cd20e61b356a18b495290712830841468c41852082902),(1,p 0x1ce70b5ac4210)] ?_
  decide +kernel

theorem step146944 : Forces 17 181 17 [1,6,4,0,13,14,8,0,15,9,0,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step115866 : Forces 17 181 16 [1,6,4,0,13,14,8,0,15,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step146939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146941⟩, True.intro⟩, True.intro⟩, step146942⟩, True.intro⟩, step146943⟩, step146944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115867 : Forces 17 181 16 [1,6,4,0,13,14,8,0,0,9,15,12,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step115868 : Forces 17 181 16 [1,6,4,0,13,14,8,0,0,9,0,12,15,0,3,2] [] Required := by
  refine collision 4 6 11 13 27 ?_
  decide +kernel

theorem step115869 : Forces 17 181 16 [1,6,4,0,13,14,8,0,0,9,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step91628 : Forces 17 181 15 [1,6,4,0,13,14,8,0,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115865⟩, step115866⟩, True.intro⟩, step115867⟩, True.intro⟩, step115868⟩, step115869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115870 : Forces 17 181 16 [1,6,4,0,13,0,8,14,0,9,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad464c4a05a4e54931478c41862083102),(4,p 0x86141ac426ad464b4a05a4e54831478c41862083102),(12,p 0x86141ac3a6ad464b4a0524e4c831478c41852082902),(8,p 0x86135ac3262d45ca4a04a4e44731458841842082102),(4,p 0x426b5a64b5a852523c63142108),(2,p 0x426b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step115871 : Forces 17 181 16 [1,6,4,15,13,0,8,14,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d272a498a1cc40c61863083182),(4,p 0x430a0d621356a325a502d272a418a1cc40c61863083182),(12,p 0x10c2835874d5a8c96940a49c99062873103186),(8,p 0x4309ad619316a2e5250252722398a),(4,p 0x2135ad325ad429291e318a),(2,p 0x2135ad16b5894a4318c)] ?_
  decide +kernel

theorem step146945 : Forces 17 181 17 [1,6,4,0,13,15,8,14,0,9,0,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d621356a3262502d2714930949478c41862083102),(4,p 0x218506b109ab5192d2816938a49878c41862083102),(12,p 0x218506b0e9ab5192d2814938949878c41852082902),(8,p 0x10c26b5864c5a8b94940949c58841842082102),(4,p 0x84d6b4c96b50a4a42108),(2,p 0x2135ad16b5894a42108)] ?_
  decide +kernel

theorem step146946 : Forces 17 181 17 [1,6,4,16,13,15,8,14,0,9,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab519312816938a4984a4a),(4,p 0x10c2835884d5a8c96940b49c524c),(12,p 0x10c2835874d5a8c96940a49c4a4c),(8,p 0x86135ac3262d45ca4a04a4e),(4,p 0x426b5a64b5a85252),(2,p 0x109ad68b5ac4a52)] ?_
  decide +kernel

theorem step146947 : Forces 17 181 17 [1,6,4,0,13,15,8,14,16,9,0,12,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d61b356a18b48b5a068c41852082902),(1,p 0x2184d6b0c98b50b5a458a41842082102),(1,p 0x74d6b45ad6)] ?_
  decide +kernel

theorem step146948 : Forces 17 181 17 [1,6,4,0,13,15,8,14,0,9,16,12,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step146949 : Forces 17 181 17 [1,6,4,0,13,15,8,14,0,9,0,12,16,0,3,2] [] Required := by
  refine collision 4 6 11 13 28 ?_
  decide +kernel

theorem step146950 : Forces 17 181 17 [1,6,4,0,13,15,8,14,0,9,0,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step115872 : Forces 17 181 16 [1,6,4,0,13,15,8,14,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step146945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146947⟩, True.intro⟩, step146948⟩, True.intro⟩, step146949⟩, step146950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115873 : Forces 17 181 16 [1,6,4,0,13,0,8,14,15,9,0,12,0,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x218506b0d9ab50c5a45ad04c831468a41852082902),(666,p 0x10c26b5864c5a85ad244731458a41842082102)] ?_
  decide +kernel

theorem step146951 : Forces 17 181 17 [1,6,4,0,13,0,8,14,0,9,15,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e54931478c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e54831478c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e4c831478c41852082902),(8,p 0x10c26b585ca4a04a4e44731458841842082102),(4,p 0x84d6b452523c63142108),(2,p 0x2135ad1294863182108)] ?_
  decide +kernel

theorem step146952 : Forces 17 181 17 [1,6,4,16,13,0,8,14,0,9,15,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step146953 : Forces 17 181 17 [1,6,4,0,13,16,8,14,0,9,15,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step146954 : Forces 17 181 17 [1,6,4,0,13,0,8,14,16,9,15,12,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x430a0d60d6ac6b544c831468c41852082902),(1,p 0xe738318c)] ?_
  decide +kernel

theorem step146955 : Forces 17 181 17 [1,6,4,0,13,0,8,14,0,9,15,12,16,0,3,2] [] Required := by
  refine priced 17 [(1,p 0x850734839864b4a0524e4c831468a41852082902),(1,p 0x8507347b985ca4a0524e44731458a41852082902)] ?_
  decide +kernel

theorem step146956 : Forces 17 181 17 [1,6,4,0,13,0,8,14,0,9,15,12,0,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1294863182108)] ?_
  decide +kernel

theorem step115874 : Forces 17 181 16 [1,6,4,0,13,0,8,14,0,9,15,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step146951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146952⟩, True.intro⟩, step146953⟩, True.intro⟩, True.intro⟩, step146954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146955⟩, step146956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115875 : Forces 17 181 16 [1,6,4,0,13,0,8,14,0,9,0,12,15,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x42839a41cc3a6ad464b4a0524e4c831478c41852082902),(541,p 0x42839a41cc366ad464b4a0524e4c831468a41852082902),(270,p 0x42839a41cc3662d45ca4a0524e44831458a41852082902)] ?_
  decide +kernel

theorem step115876 : Forces 17 181 16 [1,6,4,0,13,0,8,14,0,9,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step91629 : Forces 17 181 15 [1,6,4,0,13,0,8,14,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115871⟩, True.intro⟩, step115872⟩, True.intro⟩, True.intro⟩, step115873⟩, True.intro⟩, step115874⟩, True.intro⟩, step115875⟩, step115876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115877 : Forces 17 181 16 [1,6,4,0,13,0,8,0,14,9,0,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e54931478c41862083102),(4,p 0x86141ac426ad431692e5a0e54831478c41862083102),(12,p 0x86141ac3a6ad431692e520e4c831478c41852082902),(8,p 0x86135ac3262d42d692a4a0e44731458841842082102),(4,p 0x109ad6992d6a22420e3c63142108),(2,p 0x426b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step115878 : Forces 17 181 16 [1,6,4,15,13,0,8,0,14,9,0,12,0,0,3,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b4992d072a498a1cc40c61863083182),(4,p 0x430a0d621356a18b4972d072a418a1cc40c61863083182),(12,p 0x10c2835874d5a862d25ca41c99062873103186),(8,p 0x4309ad619316a16b495250722398a),(4,p 0x84d6b4c96b51121071e318a),(2,p 0x2135ad16b588420318c)] ?_
  decide +kernel

theorem step115879 : Forces 17 181 16 [1,6,4,0,13,15,8,0,14,9,0,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step115880 : Forces 17 181 16 [1,6,4,0,13,0,8,15,14,9,0,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step146957 : Forces 17 181 17 [1,6,4,0,13,0,8,0,14,9,15,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step146958 : Forces 17 181 17 [1,6,4,16,13,0,8,0,14,9,15,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step146959 : Forces 17 181 17 [1,6,4,0,13,16,8,0,14,9,15,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step146960 : Forces 17 181 17 [1,6,4,0,13,0,8,16,14,9,15,12,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step146961 : Forces 17 181 17 [1,6,4,0,13,0,8,0,14,9,15,12,16,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x42839a41cc2e520e4c831468c41852082902),(172,p 0x42839a41cc2a520e44731468a41852082902),(345,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step146962 : Forces 17 181 17 [1,6,4,0,13,0,8,0,14,9,15,12,0,16,3,2] [] Required := by
  refine priced 10 [(1,p 0x42735835ab2a4a0e44731458a41852082902),(1,p 0xd6b4890838f18c5122106),(2,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step115881 : Forces 17 181 16 [1,6,4,0,13,0,8,0,14,9,15,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step146957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146958⟩, True.intro⟩, step146959⟩, True.intro⟩, step146960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146961⟩, step146962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115882 : Forces 17 181 16 [1,6,4,0,13,0,8,0,14,9,0,12,15,0,3,2] [] Required := by
  refine priced 10002 [(426,p 0x42839a41cc366ad431692e520e4c831468c41852082902),(212,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(426,p 0x42839a41cc366ad431692a520e44831468a41852082902),(213,p 0x3dce16b588420318c),(638,p 0xb5ac318c)] ?_
  decide +kernel

theorem step115883 : Forces 17 181 16 [1,6,4,0,13,0,8,0,14,9,0,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step91630 : Forces 17 181 15 [1,6,4,0,13,0,8,0,14,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115878⟩, True.intro⟩, step115879⟩, True.intro⟩, step115880⟩, True.intro⟩, True.intro⟩, step115881⟩, True.intro⟩, step115882⟩, step115883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115884 : Forces 17 181 16 [1,6,4,0,13,0,8,0,0,9,14,12,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8cb25a0e54931478c41862083102),(4,p 0x86141ac20d58d6a8cae5a0e54831478c41862083102),(12,p 0x86141ac1cd58d6a8cae520e4c831478c41852082902),(8,p 0x2184d6b0baa4a0e44731458841842082102),(4,p 0x84d6b4aa2420e3c63142108),(2,p 0x84d6b499084063182108)] ?_
  decide +kernel

theorem step115885 : Forces 17 181 16 [1,6,4,15,13,0,8,0,0,9,14,12,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 26 ?_
  decide +kernel

theorem step115886 : Forces 17 181 16 [1,6,4,0,13,15,8,0,0,9,14,12,0,0,3,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step115887 : Forces 17 181 16 [1,6,4,0,13,0,8,15,0,9,14,12,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step146963 : Forces 17 181 17 [1,6,4,0,13,0,8,0,15,9,14,12,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step146964 : Forces 17 181 17 [1,6,4,16,13,0,8,0,15,9,14,12,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 26 ?_
  decide +kernel

theorem step146965 : Forces 17 181 17 [1,6,4,0,13,16,8,0,15,9,14,12,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step146966 : Forces 17 181 17 [1,6,4,0,13,0,8,16,15,9,14,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step146967 : Forces 17 181 17 [1,6,4,0,13,0,8,0,15,9,14,12,16,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x42839a41cc2e520e4c831468c41852082902),(172,p 0x42839a41cc2a520e44731468a41852082902),(345,p 0x1ce708420318c)] ?_
  decide +kernel

theorem step146968 : Forces 17 181 17 [1,6,4,0,13,0,8,0,15,9,14,12,0,16,3,2] [] Required := by
  refine priced 10 [(1,p 0x42735835ab2a4a0e44731458a41852082902),(1,p 0xd6b4890838f18c5122106),(2,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step115888 : Forces 17 181 16 [1,6,4,0,13,0,8,0,15,9,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step146963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146964⟩, True.intro⟩, step146965⟩, True.intro⟩, step146966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146967⟩, step146968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115889 : Forces 17 181 16 [1,6,4,0,13,0,8,0,0,9,14,12,15,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x10a0e690730caa520e44831468c41852082902),(1,p 0x7b9c4c8420318c),(3,p 0x4c8420318c)] ?_
  decide +kernel

theorem step115890 : Forces 17 181 16 [1,6,4,0,13,0,8,0,0,9,14,12,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b499084063182108)] ?_
  decide +kernel

theorem step91631 : Forces 17 181 15 [1,6,4,0,13,0,8,0,0,9,14,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step115884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115885⟩, True.intro⟩, step115886⟩, True.intro⟩, step115887⟩, step115888⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115889⟩, step115890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91632 : Forces 17 181 15 [1,6,4,0,13,0,8,0,0,9,0,12,14,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x85073483986cd5a8caa520e44831468c41852082902),(1,p 0xe7385ad64c8420318c),(1,p 0x5ad64c8420318c)] ?_
  decide +kernel

theorem step91633 : Forces 17 181 15 [1,6,4,0,13,0,8,0,0,9,0,12,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac99084063182108)] ?_
  decide +kernel

theorem step72064 : Forces 17 181 14 [1,6,4,0,13,0,8,0,0,9,0,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step91626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91627⟩, True.intro⟩, step91628⟩, True.intro⟩, step91629⟩, step91630⟩, True.intro⟩, step91631⟩, True.intro⟩, step91632⟩, step91633⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
