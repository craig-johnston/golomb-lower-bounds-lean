import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9047 : Forces 16 158 12 [1,3,0,0,9,0,8,0,0,6,0,10,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7cf6b0f9eb5195cb41ca92628f34618830c2),(4,p 0x7cf6b0f9ab5195ca41c990628f34518828c2),(4,p 0x7cf6b0c96b51754941c88e628b24418820c2),(2,p 0x3dad16b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step14899 : Forces 16 158 13 [1,3,11,0,9,0,8,0,0,6,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a8cae5a0e54931478c41862083102),(4,p 0x3e7b587cd5a8cae520e4c831478c41852082902),(4,p 0x3e7b5864b5a8baa4a0e44731458841842082102),(2,p 0x1ed68b5ac99084063182108)] ?_
  decide +kernel

theorem step14900 : Forces 16 158 13 [1,3,11,12,9,0,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad46572d072a498a1cc40c61863083182),(4,p 0x7cf6b0f9ab5195ca41c99062873103186),(4,p 0x1f3dac325ad45d5250722398a),(2,p 0xf6b45ad64c8420318c)] ?_
  decide +kernel

theorem step14901 : Forces 16 158 13 [1,3,11,0,9,12,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(364,p 0x1f3dac3e7ad46572d0714830941478e41862083102),(363,p 0x1f3dac3e7ad4657290714830941478c41862083102),(182,p 0x1f35ac16b59544841c2108),(546,p 0x35ad264210)] ?_
  decide +kernel

theorem step18915 : Forces 16 158 14 [1,3,11,0,9,0,8,12,0,6,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad464b4a05a4e54931478c41862083102),(4,p 0x1f3dac3e6ad464b4a0524e4c831478c41852082902),(4,p 0x1f3dac325ad45ca4a04a4e44731458841842082102),(2,p 0x7b5a2d6b1294863182108)] ?_
  decide +kernel

theorem step18916 : Forces 16 158 14 [1,3,11,13,9,0,8,12,0,6,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a325a502d272a498a1cc40c61863083182),(4,p 0x3e7b587cd5a8c96940a49c99062873103186),(4,p 0xf9ed6192d6a2e5250252722398a),(2,p 0x3dad16b5894a4318c)] ?_
  decide +kernel

theorem step18917 : Forces 16 158 14 [1,3,11,0,9,13,8,12,0,6,0,10,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0xf9ed61f3d6a325a502d2714930949478c41862083102),(555,p 0x3e7b5864c5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step18918 : Forces 16 158 14 [1,3,11,0,9,0,8,12,13,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(175,p 0xf9ed61f3d6a1ab48c5a05ace54a31478e41862083102),(176,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(877,p 0x3e7b5864c5a85ad244731458a41842082102),(176,p 0xd6b4318c)] ?_
  decide +kernel

theorem step18919 : Forces 16 158 14 [1,3,11,0,9,0,8,12,0,6,13,10,0,5,2] [] Required := by
  refine priced 10002 [(333,p 0xf9ed60f6ac7b5464c4a05a4e54831478e41862083102),(334,p 0xf9ed60f6ac7b5464b4a0524e4c831478c41852082902),(333,p 0x3e7b585ca4a04a4e44731458841842082102),(333,p 0x94a4318c)] ?_
  decide +kernel

theorem step18920 : Forces 16 158 14 [1,3,11,0,9,0,8,12,0,6,0,10,13,5,2] [] Required := by
  refine collision 6 8 12 15 20 ?_
  decide +kernel

theorem step14902 : Forces 16 158 13 [1,3,11,0,9,0,8,12,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step18915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18916⟩, True.intro⟩, step18917⟩, True.intro⟩, True.intro⟩, step18918⟩, True.intro⟩, step18919⟩, True.intro⟩, step18920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18921 : Forces 16 158 14 [1,3,11,0,9,0,8,0,12,6,0,10,0,5,2] [13] Required := by
  refine priced 118 [(4,p 0x1f3dac3e7ad431692e5a0e54931478c41862083102),(4,p 0x1f3dac3e6ad431692e520e4c831478c41852082902),(4,p 0x1f3dac325ad42d692a4a0e44731458841842082102),(2,p 0x7b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step18922 : Forces 16 158 14 [1,3,11,13,9,0,8,0,12,6,0,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed61f3d6a18b4972d072a498a1cc40c61863083182),(4,p 0x3e7b587cd5a862d25ca41c99062873103186),(4,p 0xf9ed6192d6a16b495250722398a),(2,p 0x3dad16b588420318c)] ?_
  decide +kernel

theorem step18923 : Forces 16 158 14 [1,3,11,0,9,13,8,0,12,6,0,10,0,5,2] [] Required := by
  refine priced 9999 [(503,p 0xf9ed61f3d6a1eb4992d0714830a41488e41872083902),(126,p 0x7cf6b0c98b50b5a4a94838841868a41852082902),(314,p 0x3dad16b5884202108),(755,p 0xd6b44210)] ?_
  decide +kernel

theorem step18924 : Forces 16 158 14 [1,3,11,0,9,0,8,13,12,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(175,p 0xf9ed61f3d6a1ab48c5a05ace54a31478e41862083102),(176,p 0xf9ed61f3d6a1ab48c5a05ace54a31478c41862083102),(877,p 0x3e7b5864c5a85ad244731458a41842082102),(176,p 0xd6b4318c)] ?_
  decide +kernel

theorem step18925 : Forces 16 158 14 [1,3,11,0,9,0,8,0,12,6,13,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cf6b07b563daa2e5a0e54931478c41862083102),(4,p 0x7cf6b07b5635aa2e520e4c831478c41852082902),(4,p 0x1f3dac2a4a0e44731458841842082102),(2,p 0x3dad1084063182108)] ?_
  decide +kernel

theorem step18926 : Forces 16 158 14 [1,3,11,0,9,0,8,0,12,6,0,10,13,5,2] [] Required := by
  refine collision 8 10 12 14 18 ?_
  decide +kernel

theorem step14903 : Forces 16 158 13 [1,3,11,0,9,0,8,0,12,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step18921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step18922⟩, True.intro⟩, step18923⟩, True.intro⟩, step18924⟩, True.intro⟩, True.intro⟩, step18925⟩, True.intro⟩, step18926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14904 : Forces 16 158 13 [1,3,11,0,9,0,8,0,0,6,12,10,0,5,2] [] Required := by
  refine priced 9998 [(34,p 0x1f3dac1ed58f6a8db25a0e54931478c41862083102),(478,p 0x1f3dac1ed58f6a8cae5a0e54931478c41862083102),(34,p 0x1f3dac1ed58f6a8cae5a0e4c831478c41852082902),(102,p 0x1f3dac1ed58f6a8cae520e4c831478c41852082902),(35,p 0x1f3dac1ed58f6a8cae520e4c831468a41852082902),(34,p 0x1f3dac1ed58f6a8cae520e44831468a41852082902),(136,p 0x1f3dac1ed58d6a8cae520e44831468a41852082902)] ?_
  decide +kernel

theorem step14905 : Forces 16 158 13 [1,3,11,0,9,0,8,0,0,6,0,10,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x7cd5a8baa520e44831468a41852082902),(2,p 0x64c5a8aaa420e3c731458841842082102),(1,p 0x5cb5a8aa2420e3c63142108),(1,p 0x5ad6548420318c),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step9048 : Forces 16 158 12 [1,3,11,0,9,0,8,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step14899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14900⟩, True.intro⟩, step14901⟩, True.intro⟩, step14902⟩, step14903⟩, True.intro⟩, step14904⟩, True.intro⟩, step14905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9049 : Forces 16 158 12 [1,3,0,11,9,0,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 49 [(4,p 0x3e7b587cd5a8cae520e4c8314398834518828c2),(1,p 0x3e7b5864c5a8baa520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step9050 : Forces 16 158 12 [1,3,0,0,9,11,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3e7b587cf5a8db25a0e29061482913c718838c2),(322,p 0x3e7b587cf5a8cae520e290612828f34618830c2),(323,p 0xf9ed6172d6a2a99083891c318818c2)] ?_
  decide +kernel

theorem step9051 : Forces 16 158 12 [1,3,0,0,9,0,8,11,0,6,0,10,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x3e7b587cf5a8c98940b49ca92629134618830c2),(203,p 0x3e7b587cf5a8c98940b49ca92628f34618830c2),(153,p 0x3e7b587ce5a8c96940a49c990628f2c518828c2),(101,p 0x3e7b586cc5a8b94940a49c890628d2c518828c2),(559,p 0x3e7b5864c5a8a94940949c88e628b24418820c2)] ?_
  decide +kernel

theorem step14906 : Forces 16 158 13 [1,3,0,0,9,0,8,0,11,6,0,10,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3e7b587cf5a862d25cb41ca92628f34618830c2),(4,p 0x3e7b587cd5a862d25ca41c990628f34518828c2),(4,p 0x3e7b5864b5a85ad254941c88e628b24418820c2),(2,p 0xf6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14907 : Forces 16 158 13 [1,3,12,0,9,0,8,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x1f3dac3e7ad43d69325a0e54a31488e41872083902),(76,p 0x1f3dac3262d42d692a520e44731468a41852082902),(454,p 0x1f3dac3262d42d692a4a0e44731458841842082102),(379,p 0x1f3dac3262d42d692a4a0e3c731458841842082102)] ?_
  decide +kernel

theorem step14908 : Forces 16 158 13 [1,3,0,12,9,0,8,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0x1f3dac3e6ad431692e520e4c8314398834518828c2),(257,p 0x1f3dac3662d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step14909 : Forces 16 158 13 [1,3,0,0,9,12,8,0,11,6,0,10,0,5,2] [] Required := by
  refine priced 9998 [(530,p 0x1f3dac3e7ad43969325a0e29061482913c718838c2),(38,p 0xf9ed619316a16b495290710830d2c418820c2),(265,p 0x3e7b5864b5a8a90838b1c318818c2),(190,p 0x1f35ac1084091c318818c2)] ?_
  decide +kernel

theorem step14910 : Forces 16 158 13 [1,3,0,0,9,0,8,12,11,6,0,10,0,5,2] [] Required := by
  refine priced 10005 [(385,p 0x1f3dac3e7ad4356918b40b59ca94629134618830c2),(769,p 0x7cf6b0c98b50b5a488e628b2c418820c2)] ?_
  decide +kernel

theorem step14911 : Forces 16 158 13 [1,3,0,0,9,0,8,0,11,6,12,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0xf9ed60f6ac7b545cb41ca92628f34618830c2),(4,p 0xf9ed60f6ac6b545ca41c990628f34518828c2),(4,p 0x3e7b5854941c88e628b24418820c2),(2,p 0x7b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step14912 : Forces 16 158 13 [1,3,0,0,9,0,8,0,11,6,0,10,12,5,2] [] Required := by
  refine collision 8 10 12 14 17 ?_
  decide +kernel

theorem step9052 : Forces 16 158 12 [1,3,0,0,9,0,8,0,11,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step14906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14907⟩, step14908⟩, True.intro⟩, step14909⟩, True.intro⟩, step14910⟩, True.intro⟩, True.intro⟩, step14911⟩, True.intro⟩, step14912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9053 : Forces 16 158 12 [1,3,0,0,9,0,8,0,0,6,11,10,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e7b583dab1ed5195cb41ca92628f34618830c2),(4,p 0x3e7b583dab1ad5195ca41c990628f34518828c2),(4,p 0xf9ed61754941c88e628b24418820c2),(2,p 0x1ed69321080c63091c318818c2)] ?_
  decide +kernel

theorem step9054 : Forces 16 158 12 [1,3,0,0,9,0,8,0,0,6,0,10,11,5,2] [] Required := by
  refine priced 10002 [(108,p 0xf9eb5195ca41c990628f2c518828c2),(430,p 0xf9ab51954a41c990628f2c518828c2),(107,p 0xf9ab51954a41c990628d2c518828c2),(36,p 0xd98b51754a41c88e628d2c518828c2),(287,p 0xd98b51754a41c88e628d2c418820c2),(36,p 0xd98b51754941c88e628d2c418820c2),(537,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4171 : Forces 16 158 11 [1,3,0,0,9,0,8,0,0,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step9047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9048⟩, step9049⟩, True.intro⟩, step9050⟩, True.intro⟩, step9051⟩, step9052⟩, True.intro⟩, step9053⟩, True.intro⟩, step9054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9055 : Forces 16 158 12 [1,3,0,0,9,0,8,0,0,6,0,0,10,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step9056 : Forces 16 158 12 [1,3,11,0,9,0,8,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 12 14 15 ?_
  decide +kernel

theorem step9057 : Forces 16 158 12 [1,3,0,11,9,0,8,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 10000 [(143,p 0x1f7cf5a8cae5a0e549314418834618830c2),(571,p 0x1f7cd5a8cae520e4c8314398834518828c2),(143,p 0x1f6cc5a8bae520e44831439882c518828c2),(143,p 0x1f64c5a8baa520e44731439882c518828c2)] ?_
  decide +kernel

theorem step9058 : Forces 16 158 12 [1,3,0,0,9,11,8,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(222,p 0x1f7cf5a8eae5a0e29061482913c718838c2),(222,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(223,p 0x1f7cf5a8cae520e290612828f34618830c2),(444,p 0x1b2d6b2a89083891c318818c2)] ?_
  decide +kernel

theorem step14913 : Forces 16 158 13 [1,3,0,0,9,0,8,11,0,6,0,0,10,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49ca92628f34618830c2),(4,p 0x1f7cd5a8c96940a49c990628f34518828c2),(4,p 0x1f64b5a8b94940949c88e628b24418820c2),(2,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14914 : Forces 16 158 13 [1,3,12,0,9,0,8,11,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 12 14 15 ?_
  decide +kernel

theorem step14915 : Forces 16 158 13 [1,3,0,12,9,0,8,11,0,6,0,0,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0xfbe7ad464b4a05a4e54931441883c618830c2),(113,p 0xfbe7ad464b4a05a4e549314418834518828c2),(509,p 0xfbe6ad464b4a0524e4c8314398834518828c2),(169,p 0xfb662d45cb4a0524e4c831439882c518828c2),(170,p 0xfb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step14916 : Forces 16 158 13 [1,3,0,0,9,12,8,11,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(342,p 0xfbe7ad464b4a05a4e292614929134618830c2),(342,p 0xfbe7ad464b4a0524e292612928f34618830c2),(171,p 0x1f5cb5a8a94940b1c318818c2),(427,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step14917 : Forces 16 158 13 [1,3,0,0,9,0,8,11,12,6,0,0,10,5,2] [] Required := by
  refine priced 125 [(2,p 0xfbe7ad4396918b40b59ca94629134618830c2),(4,p 0x7df356a18b48b5a0990628f2c518828c2),(3,p 0x7db316a16b48b5a0890628d2c518828c2),(2,p 0x3ec98b50b5a488e628d2c418820c2),(8,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14918 : Forces 16 158 13 [1,3,0,0,9,0,8,11,0,6,12,0,10,5,2] [] Required := by
  refine priced 10003 [(489,p 0xf9ec58f628c96940b49ca92629134618830c2),(111,p 0xf9ec58f628c96940b49c990628f2c518828c2),(122,p 0xf9ec58e628b96940a49c890628d2c518828c2),(45,p 0xf9ac58c628b96940a49c88e628d2c518828c2),(544,p 0x631829290c63091c318818c2)] ?_
  decide +kernel

theorem step14919 : Forces 16 158 13 [1,3,0,0,9,0,8,11,0,6,0,12,10,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step9059 : Forces 16 158 12 [1,3,0,0,9,0,8,11,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step14913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14914⟩, step14915⟩, True.intro⟩, step14916⟩, True.intro⟩, True.intro⟩, step14917⟩, True.intro⟩, step14918⟩, step14919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9060 : Forces 16 158 12 [1,3,0,0,9,0,8,0,11,6,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 15 17 ?_
  decide +kernel

theorem step9061 : Forces 16 158 12 [1,3,0,0,9,0,8,0,0,6,11,0,10,5,2] [] Required := by
  refine collision 9 11 12 15 17 ?_
  decide +kernel

theorem step9062 : Forces 16 158 12 [1,3,0,0,9,0,8,0,0,6,0,11,10,5,2] [] Required := by
  refine priced 10002 [(108,p 0xf9eb5195ca41c990628f2c518828c2),(430,p 0xf9ab51954a41c990628f2c518828c2),(107,p 0xf9ab51954a41c990628d2c518828c2),(36,p 0xd98b51754a41c88e628d2c518828c2),(287,p 0xd98b51754a41c88e628d2c418820c2),(36,p 0xd98b51754941c88e628d2c418820c2),(537,p 0xb96b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4172 : Forces 16 158 11 [1,3,0,0,9,0,8,0,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9056⟩, step9057⟩, True.intro⟩, step9058⟩, True.intro⟩, step9059⟩, step9060⟩, True.intro⟩, step9061⟩, step9062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4173 : Forces 16 158 11 [1,3,0,0,0,9,8,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5195cb41c520c4cf34618830c2),(4,p 0xfbef9ab5195ca41c4a0c44f34518828c2),(4,p 0xfbec96b51754941c420c3cb24418820c2),(2,p 0x7d92d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step4174 : Forces 16 158 11 [1,3,10,0,0,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(233,p 0x7df7cf5a8cb25a0e29062678e41872083902),(116,p 0x7df7cf5a8cae520e29062278c41862083102),(116,p 0x7df7ce5a8cae520e29062278c41862083102),(582,p 0x7df64c5a8baa4a0e21061e58841842082102),(348,p 0x3ecae5ad455121071a2108)] ?_
  decide +kernel

theorem step4175 : Forces 16 158 11 [1,3,0,10,0,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x7df7cf5a8cae5a0e290622394834618830c2),(555,p 0x7df64b5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step4176 : Forces 16 158 11 [1,3,0,0,10,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(326,p 0x7df7cf5a8db25a0e29061482913c718838c2),(280,p 0x7df7cf5a8cae5a0e290612828f34618830c2),(140,p 0x3efb25ad4555210710830b1c318818c2),(93,p 0x1f74b5aca90840b1c318818c2),(350,p 0x1f64b5ac99084091c318818c2),(46,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step4177 : Forces 16 158 11 [1,3,0,0,0,9,8,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x7df7cf5a8c98940b49c524c4d134618830c2),(333,p 0x7df7cf5a8c96940b49c524c45134618830c2),(167,p 0x3efb262d45ca4a04a4e3cd24418820c2),(333,p 0x3efb262d454a4a04a4e3cb24418820c2),(333,p 0x1f6572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step4178 : Forces 16 158 11 [1,3,0,0,0,9,8,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 51 [(1,p 0x7df7cf5a87ad264b41c5a0c5513c718838c2),(1,p 0x7df7cf5a87ad264b41c5a0c4cf3c718838c2),(2,p 0x7df64b5a85ad254941c420c3cd24418820c2),(1,p 0x7df64b5a85ad254941c420c3cb24418820c2),(1,p 0x1f64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step4179 : Forces 16 158 11 [1,3,0,0,0,9,8,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(141,p 0x7df3d8b1ec51b64b41c5a0c4d13c718838c2),(212,p 0x7df3d8b1ec5195cb41c5a0c44f3c618830c2),(354,p 0x7df3d8b1ec5195cb41c520c44f34518828c2),(70,p 0x3ec98c59754841c420c34b24418820c2),(389,p 0x1f318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step4180 : Forces 16 158 11 [1,3,0,0,0,9,8,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10000 [(102,p 0x7cf6b0f9eb51b5cb41c520c5513c618830c2),(82,p 0x7cf6b0f9eb51b5cb41c520c4cf3c618830c2),(82,p 0x7cf6b0f9eb5195cb41c520c4cf3c618830c2),(163,p 0x7cf6b0f9eb5195ca41c520c4cf34618830c2),(82,p 0x7cf6b0f9eb5195ca41c520c44f34618830c2),(491,p 0x7cf6b0c98b51754941c420c3cb24418820c2),(82,p 0x7cf6b0c98b51554841c420c3cb24418820c2),(41,p 0x3e7b5864b5a8aa6420e3cb24318818c2)] ?_
  decide +kernel

theorem step4181 : Forces 16 158 11 [1,3,0,0,0,9,8,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 5 7 12 15 17 ?_
  decide +kernel

theorem step1623 : Forces 16 158 10 [1,3,0,0,0,9,8,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4174⟩, step4175⟩, step4176⟩, True.intro⟩, True.intro⟩, step4177⟩, step4178⟩, True.intro⟩, step4179⟩, step4180⟩, step4181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4182 : Forces 16 158 11 [1,3,0,0,0,0,8,9,0,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb5192d281693954cf34618830c2),(4,p 0xfbef9ab5192d2814939344f34518828c2),(4,p 0xfbec96b51729281293913cb24418820c2),(2,p 0x7d92d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step9063 : Forces 16 158 12 [1,3,10,0,0,0,8,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49caa678c41862083102),(4,p 0x7df7cd5a8c96940a49c9a278c41852082902),(4,p 0x7df64b5a8b94940949c89e58841842082102),(2,p 0x3ec96b5894a46962108)] ?_
  decide +kernel

theorem step9064 : Forces 16 158 12 [1,3,10,11,0,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3efbe7ad464b4a05a4e55120a40e51862883142),(1429,p 0x3ecae5ad45494a07962948)] ?_
  decide +kernel

theorem step14920 : Forces 16 158 13 [1,3,10,0,11,0,8,9,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14921 : Forces 16 158 13 [1,3,10,12,11,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step14922 : Forces 16 158 13 [1,3,10,0,11,12,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(169,p 0x1f7df3d6a325a502d2714930a49488e41872083902),(509,p 0x1f7df3d6a325a502d2714930949478c41862083102),(508,p 0x3ec96b58a4a42108),(339,p 0x366318)] ?_
  decide +kernel

theorem step14923 : Forces 16 158 13 [1,3,10,0,11,0,8,9,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14924 : Forces 16 158 13 [1,3,10,0,11,0,8,9,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step14925 : Forces 16 158 13 [1,3,10,0,11,0,8,9,0,6,0,12,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0x1f3dac3e7ad464c4a05a4e54931478c41862083102),(384,p 0x1f3dac3662d45ca4a0524e44831458a41852082902),(385,p 0x1f3dac3262d454a4a04a4e44731458841842082102),(384,p 0x1ad68b5ac318c)] ?_
  decide +kernel

theorem step14926 : Forces 16 158 13 [1,3,10,0,11,0,8,9,0,6,0,0,12,5,2] [] Required := by
  refine collision 6 8 12 14 17 ?_
  decide +kernel

theorem step9065 : Forces 16 158 12 [1,3,10,0,11,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14921⟩, True.intro⟩, step14922⟩, True.intro⟩, True.intro⟩, step14923⟩, True.intro⟩, step14924⟩, step14925⟩, step14926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9066 : Forces 16 158 12 [1,3,10,0,0,11,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(298,p 0x3efbe7ad464b4a05a4e29262688e41862083102),(59,p 0x3efbe7ad464b4a05a4e29262678c41862083102),(119,p 0x3efbe7ad464b4a0524e29262278c41862083102),(595,p 0x1f7d9316a2e525025271e58841842082102),(239,p 0x3ecae5ad429291a2108)] ?_
  decide +kernel

theorem step9067 : Forces 16 158 12 [1,3,10,0,0,0,8,9,11,6,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step9068 : Forces 16 158 12 [1,3,10,0,0,0,8,9,0,6,11,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step9069 : Forces 16 158 12 [1,3,10,0,0,0,8,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(167,p 0x3e7b587cf5a8c98940b49caa678c41862083102),(333,p 0x3e7b587cf5a8c96940b49caa278c41862083102),(167,p 0x3e7b5864c5a8b94940a49c89e58a41842082102),(500,p 0x3e7b5864c5a8a94940949c89e58841842082102),(500,p 0x294a)] ?_
  decide +kernel

theorem step9070 : Forces 16 158 12 [1,3,10,0,0,0,8,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5894a46962108)] ?_
  decide +kernel

theorem step4183 : Forces 16 158 11 [1,3,10,0,0,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step9064⟩, step9065⟩, step9066⟩, True.intro⟩, True.intro⟩, step9067⟩, True.intro⟩, step9068⟩, step9069⟩, step9070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4184 : Forces 16 158 11 [1,3,0,10,0,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(129,p 0x7df7cf5a8c96940b49caa2414834618830c2),(389,p 0x7df7cf5a8c96940b49caa2414834618828c2),(48,p 0x7df6cc5a8b96940a49c89e31482c518828c2),(97,p 0x7df6cc5a8b94940a49c89e31482c518828c2),(49,p 0x7df64c5a8b94940a49c89e31482c518828c2),(388,p 0x7df64b5a8b94940949c89e294824418820c2),(17,p 0x3ecae5ad45494a0796294824418820c2)] ?_
  decide +kernel

theorem step9071 : Forces 16 158 12 [1,3,0,0,10,0,8,9,0,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a8c96940b49ca92628f34618830c2),(4,p 0x7df7cd5a8c96940a49c990628f34518828c2),(4,p 0x7df64b5a8b94940949c88e628b24418820c2),(2,p 0xfb25ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14927 : Forces 16 158 13 [1,3,11,0,10,0,8,9,0,6,0,0,0,5,2] [12] Required := by
  refine priced 118 [(4,p 0x3efbe7ad464b4a05a4e54931478c41862083102),(4,p 0x3efbe6ad464b4a0524e4c831478c41852082902),(4,p 0x3efb25ad45ca4a04a4e44731458841842082102),(2,p 0x7d92d6b1294863182108)] ?_
  decide +kernel

theorem step14928 : Forces 16 158 13 [1,3,11,12,10,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f7df3d6a325a502d272a498a1cc40c61863083182),(4,p 0x7df7cd5a8c96940a49c99062873103186),(4,p 0x1f7d92d6a2e5250252722398a),(2,p 0x3ec96b5894a4318c)] ?_
  decide +kernel

theorem step14929 : Forces 16 158 13 [1,3,11,0,10,12,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(169,p 0x1f7df3d6a325a502d2714930a49488e41872083902),(509,p 0x1f7df3d6a325a502d2714930949478c41862083102),(508,p 0x3ec96b58a4a42108),(339,p 0x366318)] ?_
  decide +kernel

theorem step14930 : Forces 16 158 13 [1,3,11,0,10,0,8,9,12,6,0,0,0,5,2] [] Required := by
  refine priced 8 [(1,p 0xfbec98b50b5a45ad044831458a41852082902),(2,p 0x1b64b5ac318c)] ?_
  decide +kernel

theorem step14931 : Forces 16 158 13 [1,3,11,0,10,0,8,9,0,6,12,0,0,5,2] [] Required := by
  refine priced 10000 [(568,p 0x1f7cf62c7b1464b4a05a4e54931478c41862083102),(63,p 0x1f7cf62c6b1464b4a05a4e4c831478c41852082902),(63,p 0x1f7cf62c6b1464b4a0524e44831468a41852082902),(126,p 0x1f7cd62c63145cb4a0524e44731458a41852082902),(347,p 0x1f318c1294863182108)] ?_
  decide +kernel

theorem step14932 : Forces 16 158 13 [1,3,11,0,10,0,8,9,0,6,0,12,0,5,2] [] Required := by
  refine priced 10003 [(269,p 0x1f3dac3e7ad464c4a05a4e54931488c41862083102),(209,p 0x1f3dac3e7ad464b4a05a4e54831478c41852082902),(119,p 0x1f3dac3662d45ca4a0524e44831468a41852082902),(30,p 0x1f3dac3662d45ca4a0524e44731458a41842082102),(537,p 0x1f3dac3262d454a4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step14933 : Forces 16 158 13 [1,3,11,0,10,0,8,9,0,6,0,0,12,5,2] [] Required := by
  refine collision 6 8 12 14 17 ?_
  decide +kernel

theorem step9072 : Forces 16 158 12 [1,3,11,0,10,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step14927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step14928⟩, True.intro⟩, step14929⟩, True.intro⟩, True.intro⟩, step14930⟩, True.intro⟩, step14931⟩, step14932⟩, step14933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9073 : Forces 16 158 12 [1,3,0,11,10,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(111,p 0x3efbe72d464b4a05a4e549314418834618830c2),(111,p 0x3efbe6ad464b4a05a4e549314418834518828c2),(556,p 0x3efbe6ad464b4a0524e4c8314398834518828c2),(222,p 0x3efb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step9074 : Forces 16 158 12 [1,3,0,0,10,11,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(104,p 0x3efbe7ad464b4a05a4e29261492913c718838c2),(521,p 0x3efbe7ad464b4a05a4e292612928f34618830c2),(208,p 0xfbec96b517292812938b24418820c2),(105,p 0x7df5cb5a8a92940b1c318818c2),(208,p 0x7d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step9075 : Forces 16 158 12 [1,3,0,0,10,0,8,9,11,6,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step9076 : Forces 16 158 12 [1,3,0,0,10,0,8,9,0,6,11,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step9077 : Forces 16 158 12 [1,3,0,0,10,0,8,9,0,6,0,11,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x3e7b587cf5a8c98940b49ca92629134618830c2),(203,p 0x3e7b587cf5a8c98940b49ca92628f34618830c2),(153,p 0x3e7b587ce5a8c96940a49c990628f2c518828c2),(101,p 0x3e7b586cc5a8b94940a49c890628d2c518828c2),(559,p 0x3e7b5864c5a8a94940949c88e628b24418820c2)] ?_
  decide +kernel

theorem step14934 : Forces 16 158 13 [1,3,0,0,10,0,8,9,0,6,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8c96940b49ca92628f34618830c2),(4,p 0x1f7cd5a8c96940a49c990628f34518828c2),(4,p 0x1f64b5a8b94940949c88e628b24418820c2),(2,p 0x325ad625290c63091c318818c2)] ?_
  decide +kernel

theorem step14935 : Forces 16 158 13 [1,3,12,0,10,0,8,9,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step14936 : Forces 16 158 13 [1,3,0,12,10,0,8,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 9999 [(56,p 0xfbe7ad464b4a05a4e54931441883c618830c2),(113,p 0xfbe7ad464b4a05a4e549314418834518828c2),(509,p 0xfbe6ad464b4a0524e4c8314398834518828c2),(169,p 0xfb662d45cb4a0524e4c831439882c518828c2),(170,p 0xfb262d45ca4a0524e44731431882c518828c2)] ?_
  decide +kernel

theorem step14937 : Forces 16 158 13 [1,3,0,0,10,12,8,9,0,6,0,0,11,5,2] [] Required := by
  refine priced 10003 [(342,p 0xfbe7ad464b4a05a4e292614929134618830c2),(342,p 0xfbe7ad464b4a0524e292612928f34618830c2),(171,p 0x1f5cb5a8a94940b1c318818c2),(427,p 0x192d6b1294891c318818c2)] ?_
  decide +kernel

theorem step14938 : Forces 16 158 13 [1,3,0,0,10,0,8,9,12,6,0,0,11,5,2] [] Required := by
  refine collision 8 10 12 15 18 ?_
  decide +kernel

theorem step14939 : Forces 16 158 13 [1,3,0,0,10,0,8,9,0,6,12,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step14940 : Forces 16 158 13 [1,3,0,0,10,0,8,9,0,6,0,12,11,5,2] [] Required := by
  refine priced 9999 [(56,p 0x7cf5a8c96940a49ca92629134618830c2),(169,p 0x7cf5a8c96940a49ca92628f2c518828c2),(393,p 0x7cd5a8b94940a49c890628d2c518828c2),(449,p 0x6cc5a8b94940a49c890628d2c418820c2),(281,p 0x64b5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step9078 : Forces 16 158 12 [1,3,0,0,10,0,8,9,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step14934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14935⟩, step14936⟩, True.intro⟩, step14937⟩, True.intro⟩, True.intro⟩, step14938⟩, True.intro⟩, step14939⟩, step14940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4185 : Forces 16 158 11 [1,3,0,0,10,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9072⟩, step9073⟩, True.intro⟩, step9074⟩, True.intro⟩, True.intro⟩, step9075⟩, True.intro⟩, step9076⟩, step9077⟩, step9078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4186 : Forces 16 158 11 [1,3,0,0,0,10,8,9,0,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x7df7cf5a8c98940b49c524c4d134618830c2),(333,p 0x7df7cf5a8c96940b49c524c45134618830c2),(167,p 0x3efb262d45ca4a04a4e3cd24418820c2),(333,p 0x3efb262d454a4a04a4e3cb24418820c2),(333,p 0x1f6572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step4187 : Forces 16 158 11 [1,3,0,0,0,0,8,9,10,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x7df7cf5a862d22d6816b3954cf3c618830c2),(400,p 0x3efbe6ad4316916b41344f2c518828c2),(133,p 0x1f7d92d6a16b4913cb2c418820c2),(267,p 0x1f7d92d6a16b4913cb24418820c2),(133,p 0xfb2b96b50f3491c318818c2)] ?_
  decide +kernel

theorem step4188 : Forces 16 158 11 [1,3,0,0,0,0,8,9,0,6,10,0,0,5,2] [] Required := by
  refine priced 10002 [(98,p 0x7df3d8b1ec51b31281893975513c718838c2),(158,p 0x7df3d8b1ec5192d281693954513c618830c2),(393,p 0x7df3d8b1ec5192d2816939544f34518828c2),(79,p 0x7df358b18c5172d2814939144d2c518828c2),(39,p 0x7db318b18c517292812939134b2c418820c2),(20,p 0x7db318b18c517292812939134b24418820c2),(39,p 0x3ec98c597292812939134b24418820c2),(403,p 0x1f318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step4189 : Forces 16 158 11 [1,3,0,0,0,0,8,9,0,6,0,10,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x7cf6b0f9eb51931281893955513c618830c2),(98,p 0x7cf6b0f9eb5192d2814939344f34518828c2),(196,p 0x7cf6b0f9ab5192d2814939344f34518828c2),(98,p 0x7cf6b0f9ab5192d2814939344d2c518828c2),(588,p 0x7cf6b0c98b51529281293913cb24418820c2),(99,p 0x529418c6)] ?_
  decide +kernel

theorem step4190 : Forces 16 158 11 [1,3,0,0,0,0,8,9,0,6,0,0,10,5,2] [] Required := by
  refine collision 6 8 12 15 17 ?_
  decide +kernel

theorem step1624 : Forces 16 158 10 [1,3,0,0,0,0,8,9,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4183⟩, step4184⟩, step4185⟩, step4186⟩, True.intro⟩, True.intro⟩, step4187⟩, True.intro⟩, step4188⟩, step4189⟩, step4190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4191 : Forces 16 158 11 [1,3,0,0,0,0,8,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 118 [(4,p 0xfbef9eb50c5a4b9683954cf34618830c2),(4,p 0xfbef9ab50c5a4b94839344f34518828c2),(4,p 0xfbec96b50b5a4a9283913cb24418820c2),(2,p 0x7d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4192 : Forces 16 158 11 [1,3,10,0,0,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(26,p 0x7df7cf5a87ad264b41cbaa88e41872083902),(238,p 0x7df7cf5a87ad264b41caaa78e41872083902),(26,p 0x7df7cf5a862d264b41caaa78e41872083902),(79,p 0x7df6cc5a862d25ca41c89e68a41852082902),(27,p 0x7df6cc5a862d254a41c89e68a41852082902),(79,p 0x7df64c5a85ad254a41c89e68a41852082902),(554,p 0x7df64c5a85ad254a41c89e58a41842082102),(343,p 0xfb2b96b5084207962108),(158,p 0x6d92d6b1a294a)] ?_
  decide +kernel

theorem step4193 : Forces 16 158 11 [1,3,0,10,0,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(77,p 0x7df7cf5a87ad264b41cbaa49483c718838c2),(357,p 0x7df7cf5a86ad25cb41caa2394834618830c2),(19,p 0x7df6cc5a85ad25ca41c99e39482c518828c2),(29,p 0x7df6cc5a85ad254a41c89e31482c518828c2),(540,p 0x7df64c5a85ad254a41c89e31482c418820c2),(58,p 0x7db5cb5a85ad24c841c79a294824418820c2)] ?_
  decide +kernel

theorem step9079 : Forces 16 158 12 [1,3,0,0,10,0,8,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 118 [(4,p 0x7df7cf5a862d25cb41ca92628f34618830c2),(4,p 0x7df7cd5a862d25ca41c990628f34518828c2),(4,p 0x7df64b5a85ad254941c88e628b24418820c2),(2,p 0xfb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step9080 : Forces 16 158 12 [1,3,11,0,10,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step9081 : Forces 16 158 12 [1,3,0,11,10,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(51,p 0x3efbe7ad43d6936620e5ca31449883c718838c2),(25,p 0x3efbe7ad435692e5a0e54a31441883c718838c2),(76,p 0x3efbe6ad431692e5a0e4c8314398834518828c2),(559,p 0x3efbe6ad431692e520e4c8314398834518828c2),(76,p 0x3efba62d431692e520e4c831439882c518828c2),(203,p 0x3efb25ad42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step9082 : Forces 16 158 12 [1,3,0,0,10,11,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(267,p 0x3efbe7ad43d69325a0e29061482933c718838c2),(266,p 0x3efbe7ad431692e5a0e290612828f34618830c2),(267,p 0x1f7d92d6a16b495250710830b24418820c2),(400,p 0x7d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step9083 : Forces 16 158 12 [1,3,0,0,10,0,8,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(339,p 0x3efbe7ad4356918b40b59ca94629134618830c2),(85,p 0x3efbe72d4316918b40b59ca92628f34518828c2),(254,p 0x1f7d9316a16b48b5a088e628b2c518828c2),(452,p 0xfbec96b50b5a488e628b24418820c2),(28,p 0x1f6572d6a0c63091c318818c2)] ?_
  decide +kernel

theorem step9084 : Forces 16 158 12 [1,3,0,0,10,0,8,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 99 [(6,p 0x3ef9ec58f62863125cb41ca92628f34618830c2),(1,p 0x3ef9cc58d62863125cb41c88e628d2c518828c2),(1,p 0x3ef9ac58c62863125cb41c88e628d2c518828c2),(3,p 0x3e631821080c63091c318818c2)] ?_
  decide +kernel

theorem step9085 : Forces 16 158 12 [1,3,0,0,10,0,8,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 61 [(2,p 0x3e7b587cf5a87ad264b41ca9462913c718838c2),(1,p 0x3e7b5864c5a85ad254a41c88e628d2c418820c2),(1,p 0x3e7b5864c5a85ad254a41c88e628b24418820c2),(3,p 0x3e7b5864c5a85ad254941c78e628b24418820c2)] ?_
  decide +kernel

theorem step14941 : Forces 16 158 13 [1,3,0,0,10,0,8,0,9,6,0,0,11,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step14942 : Forces 16 158 13 [1,3,12,0,10,0,8,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 12 14 16 ?_
  decide +kernel

theorem step14943 : Forces 16 158 13 [1,3,0,12,10,0,8,0,9,6,0,0,11,5,2] [] Required := by
  refine priced 10002 [(156,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(157,p 0xfbe7ad43d69325a0e54a31441883c618830c2),(156,p 0xfba62d431692e520e4c731439882c518828c2),(468,p 0xfb662d42d692a520e44731431882c518828c2)] ?_
  decide +kernel

theorem step14944 : Forces 16 158 13 [1,3,0,0,10,12,8,0,9,6,0,0,11,5,2] [] Required := by
  refine priced 10006 [(455,p 0xfbe7ad43d692e5a0e29061482913c618830c2),(454,p 0x7d92d6a16b495250710830d24418820c2),(455,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step14945 : Forces 16 158 13 [1,3,0,0,10,0,8,12,9,6,0,0,11,5,2] [] Required := by
  refine priced 125 [(2,p 0xfbe7ad4396918b40b59ca94629134618830c2),(4,p 0x7df356a18b48b5a0990628f2c518828c2),(3,p 0x7db316a16b48b5a0890628d2c518828c2),(2,p 0x3ec98b50b5a488e628d2c418820c2),(8,p 0x1b5cb5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step14946 : Forces 16 158 13 [1,3,0,0,10,0,8,0,9,6,12,0,11,5,2] [] Required := by
  refine collision 9 11 12 15 18 ?_
  decide +kernel

theorem step14947 : Forces 16 158 13 [1,3,0,0,10,0,8,0,9,6,0,12,11,5,2] [] Required := by
  refine priced 10004 [(273,p 0x7cf5a87ad264b41ca9462913c718838c2),(28,p 0x7cf5a86ad25cb41ca90628f2c518828c2),(409,p 0x6cc5a85ad254a41c88e628d2c418820c2),(356,p 0x64c5a85ad254941c78e628b24418820c2),(218,p 0x2e5ad44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step9086 : Forces 16 158 12 [1,3,0,0,10,0,8,0,9,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step14941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14942⟩, step14943⟩, True.intro⟩, step14944⟩, True.intro⟩, step14945⟩, True.intro⟩, True.intro⟩, step14946⟩, step14947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4194 : Forces 16 158 11 [1,3,0,0,10,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9080⟩, step9081⟩, True.intro⟩, step9082⟩, True.intro⟩, step9083⟩, True.intro⟩, True.intro⟩, step9084⟩, step9085⟩, step9086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4195 : Forces 16 158 11 [1,3,0,0,0,10,8,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 51 [(1,p 0x7df7cf5a87ad264b41c5a0c5513c718838c2),(1,p 0x7df7cf5a87ad264b41c5a0c4cf3c718838c2),(2,p 0x7df64b5a85ad254941c420c3cd24418820c2),(1,p 0x7df64b5a85ad254941c420c3cb24418820c2),(1,p 0x1f64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step4196 : Forces 16 158 11 [1,3,0,0,0,0,8,10,9,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(267,p 0x7df7cf5a862d22d6816b3954cf3c618830c2),(400,p 0x3efbe6ad4316916b41344f2c518828c2),(133,p 0x1f7d92d6a16b4913cb2c418820c2),(267,p 0x1f7d92d6a16b4913cb24418820c2),(133,p 0xfb2b96b50f3491c318818c2)] ?_
  decide +kernel

theorem step4197 : Forces 16 158 11 [1,3,0,0,0,0,8,0,9,6,10,0,0,5,2] [] Required := by
  refine priced 10005 [(152,p 0x7df3d8b1ec50f624c9883975533c718838c2),(151,p 0x7df3d8b1ec50e624c9683974cf3c718838c2),(76,p 0x7df3d8b1ec50c624b9683954cf34618830c2),(303,p 0x7df3d8b1ac50c624b9683933cf2c518828c2),(76,p 0x7cc630a92838f2cb24418820c2),(454,p 0x1f318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step4198 : Forces 16 158 11 [1,3,0,0,0,0,8,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 10000 [(303,p 0x7cf6b0f9eb50f5a4c96839554f3c718838c2),(455,p 0x7cf6b0c98b50b5a4a9483913cd24418820c2),(454,p 0x7cf6b0c98b50b5a4a92838f3cb24418820c2)] ?_
  decide +kernel

theorem step4199 : Forces 16 158 11 [1,3,0,0,0,0,8,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 8 10 12 14 15 ?_
  decide +kernel

theorem step1625 : Forces 16 158 10 [1,3,0,0,0,0,8,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4192⟩, step4193⟩, step4194⟩, step4195⟩, True.intro⟩, step4196⟩, True.intro⟩, True.intro⟩, step4197⟩, step4198⟩, step4199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1626 : Forces 16 158 10 [1,3,0,0,0,0,8,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 9999 [(11,p 0xfbe7b163d8a3ac9683974d13c718838c2),(12,p 0xfbe7b163d8a32b9683954d13c718838c2),(69,p 0xfbe7b163d8a32b9683954cf3c618830c2),(310,p 0xfbe7b163d8a32b9683954cf34618830c2),(69,p 0xfbe7b163d8a32b96839344f34618830c2),(275,p 0xfbe7b16398a32b96839344f2c518828c2),(23,p 0xfbe6b16318a2eb9483913cd2c518828c2),(379,p 0x1f318c2a890838f2c924318818c2)] ?_
  decide +kernel

end Pure16L158
