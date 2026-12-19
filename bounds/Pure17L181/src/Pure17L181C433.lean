import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20968 : Forces 17 181 12 [1,3,0,0,9,0,6,0,10,8,0,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x2186184d5a862d264b41ca92628f34618830c2),(4,p 0x2186184d5a862d25cb41ca90628f34618830c2),(12,p 0x2186174d5a862d25ca41c990628f34518828c2),(8,p 0x2185b64c5a85ad254941c88e628b24418820c2),(4,p 0x10b6cb25ad444841c78c62891c318818c2),(2,p 0x42db25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step40616 : Forces 17 181 13 [1,3,11,0,9,0,6,0,10,8,0,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30c26ad43169325a0e54931478c41862083102),(4,p 0x10c30c26ad431692e5a0e54831478c41862083102),(12,p 0x10c30ba6ad431692e520e4c831478c41852082902),(8,p 0x10c2db262d42d692a4a0e44731458841842082102),(4,p 0x85b6592d6a22420e3c63142108),(2,p 0x216d92d6b1084063182108)] ?_
  decide +kernel

theorem step40617 : Forces 17 181 13 [1,3,11,12,9,0,6,0,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x861861356a18b4992d072a498a1cc40c61863083182),(4,p 0x861861356a18b4972d072a418a1cc40c61863083182),(12,p 0x2186174d5a862d25ca41c99062873103186),(8,p 0x8616d9316a16b495250722398a),(4,p 0x42db2c96b51121071e318a),(2,p 0x10b6c96b588420318c)] ?_
  decide +kernel

theorem step40618 : Forces 17 181 13 [1,3,11,0,9,12,6,0,10,8,0,0,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step40619 : Forces 17 181 13 [1,3,11,0,9,0,6,12,10,8,0,0,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step40620 : Forces 17 181 13 [1,3,11,0,9,0,6,0,10,8,12,0,0,0,5,2] [] Required := by
  refine priced 9995 [(317,p 0x86185062c8314398932620e5ca31488e41872083902),(159,p 0x86184d62c6b1431892e5a0e4c831478a41852082902),(476,p 0x430b66316318a2a4a0e3c731458a41842082102),(159,p 0x85b318c1084073182108),(159,p 0x3a6b5a)] ?_
  decide +kernel

theorem step40621 : Forces 17 181 13 [1,3,11,0,9,0,6,0,10,8,0,12,0,0,5,2] [] Required := by
  refine priced 9999 [(278,p 0x86141ac427ad4356932620e54a31478e41872083902),(555,p 0x86141ac366ad431692e520e4c831478a41852082902),(1111,p 0x739c)] ?_
  decide +kernel

theorem step63122 : Forces 17 181 14 [1,3,11,0,9,0,6,0,10,8,0,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step63123 : Forces 17 181 14 [1,3,11,13,9,0,6,0,10,8,0,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step63124 : Forces 17 181 14 [1,3,11,0,9,13,6,0,10,8,0,0,12,0,5,2] [] Required := by
  refine priced 9999 [(392,p 0x42839a861396a1ab4992d0716830a41478e41872083902),(196,p 0x42839a85d356a1ab4972d0714830941478e41862083102),(981,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step63125 : Forces 17 181 14 [1,3,11,0,9,0,6,13,10,8,0,0,12,0,5,2] [] Required := by
  refine priced 10005 [(152,p 0x2141cd42d98b50c5a45ad054931478e41862083102),(833,p 0x2141cd42d98b50c5a45ad04c831468a41852082902),(76,p 0x850734db25ad444731458841842082102),(681,p 0x739c64b5ac318c)] ?_
  decide +kernel

theorem step125845 : Forces 17 181 17 [1,3,11,0,9,0,6,0,10,8,13,0,12,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step125846 : Forces 17 181 17 [1,3,11,16,9,0,6,0,10,8,13,0,12,0,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step125847 : Forces 17 181 17 [1,3,11,0,9,16,6,0,10,8,13,0,12,0,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step125848 : Forces 17 181 17 [1,3,11,0,9,0,6,16,10,8,13,0,12,0,5,2] [] Required := by
  refine priced 10001 [(161,p 0x10a0e6a1418b1ec50d624631054a31488e41872083902),(807,p 0x42839a84d62c6b144c831468a41852082902),(484,p 0xe738318c)] ?_
  decide +kernel

theorem step125849 : Forces 17 181 17 [1,3,11,0,9,0,6,0,10,8,13,16,12,0,5,2] [] Required := by
  refine priced 23 [(1,p 0x850734839841cb2e5a0e54931478e41862083102),(1,p 0x42839a41cc2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step125850 : Forces 17 181 17 [1,3,11,0,9,0,6,0,10,8,13,0,12,16,5,2] [] Required := by
  refine collision 9 11 13 15 21 ?_
  decide +kernel

theorem step99955 : Forces 17 181 16 [1,3,11,0,9,0,6,0,10,8,13,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step125845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125846⟩, True.intro⟩, step125847⟩, True.intro⟩, step125848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125849⟩, True.intro⟩, step125850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79568 : Forces 17 181 15 [1,3,11,0,9,0,6,0,10,8,13,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step99955
  decide +kernel

theorem step63126 : Forces 17 181 14 [1,3,11,0,9,0,6,0,10,8,13,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step79568
  decide +kernel

theorem step63127 : Forces 17 181 14 [1,3,11,0,9,0,6,0,10,8,0,13,12,0,5,2] [] Required := by
  refine priced 10002 [(83,p 0x42839a41cc4282d4356932620e54a31478e41872083902),(584,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(250,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(333,p 0x3dce16b588420318c)] ?_
  decide +kernel

theorem step63128 : Forces 17 181 14 [1,3,11,0,9,0,6,0,10,8,0,0,12,13,5,2] [] Required := by
  refine collision 8 10 13 15 18 ?_
  decide +kernel

theorem step40622 : Forces 17 181 13 [1,3,11,0,9,0,6,0,10,8,0,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step63122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63123⟩, True.intro⟩, step63124⟩, True.intro⟩, step63125⟩, True.intro⟩, True.intro⟩, step63126⟩, step63127⟩, True.intro⟩, step63128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40623 : Forces 17 181 13 [1,3,11,0,9,0,6,0,10,8,0,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b1084063182108)] ?_
  decide +kernel

theorem step20969 : Forces 17 181 12 [1,3,11,0,9,0,6,0,10,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step40616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40617⟩, True.intro⟩, step40618⟩, True.intro⟩, step40619⟩, True.intro⟩, True.intro⟩, step40620⟩, step40621⟩, step40622⟩, step40623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20970 : Forces 17 181 12 [1,3,0,11,9,0,6,0,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 9997 [(196,p 0x10c30c26ad43169325a0e549314398834618830c2),(588,p 0x10c30ba6ad431692e520e4c8314398834518828c2),(196,p 0x10c2db262d42d692a520e44731439882c518828c2),(393,p 0xe7385ad6)] ?_
  decide +kernel

theorem step20971 : Forces 17 181 12 [1,3,0,0,9,11,6,0,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(219,p 0x10c30c282d43969325a0e2d061482913c718838c2),(124,p 0x10c30ba6ad435692e5a0e2d061482913c718838c2),(106,p 0x10c30ba6ad431692e520e290612828f34518828c2),(129,p 0x10c30ba6ad431692e520e250610828f34518828c2),(107,p 0x10c30ba6ad431692e520e250610828f2c518828c2),(73,p 0x2185b5cb5a899083891c318818c2),(441,p 0x216d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step20972 : Forces 17 181 12 [1,3,0,0,9,0,6,11,10,8,0,0,0,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x10c30c26ad4316918b40b59ca92628f34618830c2),(1,p 0x86185d356a18b48b5a0990628f34518828c2),(2,p 0x430b6c98b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step20973 : Forces 17 181 12 [1,3,0,0,9,0,6,0,10,8,11,0,0,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x10c30a0c590628731264c41cb9462913c718838c2),(1,p 0x8616cc62c631454941c78e628b2c418820c2),(1,p 0x8616cc62c631454941c78e628b24418820c2)] ?_
  decide +kernel

theorem step20974 : Forces 17 181 12 [1,3,0,0,9,0,6,0,10,8,0,11,0,0,5,2] [] Required := by
  refine priced 10003 [(150,p 0x10c283588505a872d264c41cb9462913c718838c2),(76,p 0x10c2835884e5a86ad264c41ca9462913c718838c2),(150,p 0x10c2835874d5a862d25ca41c990628f34518828c2),(451,p 0x10c283586cd5a862d25ca41c990628f2c518828c2),(1053,p 0xe73818c6)] ?_
  decide +kernel

theorem step40624 : Forces 17 181 13 [1,3,0,0,9,0,6,0,10,8,0,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a184d5a862d264b41ca92628f34618830c2),(4,p 0x10a0e6a184d5a862d25cb41ca90628f34618830c2),(12,p 0x10a0e6a174d5a862d25ca41c990628f34518828c2),(8,p 0x10a0e69b64c5a85ad254941c88e628b24418820c2),(4,p 0x10738cb25ad444841c78c62891c318818c2),(2,p 0x41ce325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step63129 : Forces 17 181 14 [1,3,12,0,9,0,6,0,10,8,0,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350c26ad43169325a0e54931478c41862083102),(4,p 0x8507350c26ad431692e5a0e54831478c41862083102),(12,p 0x8507350ba6ad431692e520e4c831478c41852082902),(8,p 0x850734db262d42d692a4a0e44731458841842082102),(4,p 0x839c6592d6a22420e3c63142108),(2,p 0x20e7192d6b1084063182108)] ?_
  decide +kernel

theorem step63130 : Forces 17 181 14 [1,3,12,13,9,0,6,0,10,8,0,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a861356a18b4992d072a498a1cc40c61863083182),(4,p 0x42839a861356a18b4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a174d5a862d25ca41c99062873103186),(8,p 0x42839a6d9316a16b495250722398a),(4,p 0x41ce32c96b51121071e318a),(2,p 0x10738c96b588420318c)] ?_
  decide +kernel

theorem step63131 : Forces 17 181 14 [1,3,12,0,9,13,6,0,10,8,0,0,11,0,5,2] [] Required := by
  refine priced 9999 [(392,p 0x42839a861396a1ab4992d0716830a41478e41872083902),(196,p 0x42839a85d356a1ab4972d0714830941478e41862083102),(981,p 0x10738c96b5884202108)] ?_
  decide +kernel

theorem step63132 : Forces 17 181 14 [1,3,12,0,9,0,6,13,10,8,0,0,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0x42839a861356a18b48c5a05ace54931478c41862083102),(1,p 0x2141cd42e9ab50c5a45ad04c831478c41852082902),(2,p 0x10a0e69b64c5a85ad244731458841842082102)] ?_
  decide +kernel

theorem step63133 : Forces 17 181 14 [1,3,12,0,9,0,6,0,10,8,13,0,11,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0x42839a85062c83143989325a0e5ca31488e41872083902),(271,p 0x42839a84d62c6b1431892e520e4c831478a41852082902),(540,p 0x2141cd366316318a2a4a0e3c731458841842082102)] ?_
  decide +kernel

theorem step63134 : Forces 17 181 14 [1,3,12,0,9,0,6,0,10,8,0,13,11,0,5,2] [] Required := by
  refine priced 10002 [(83,p 0x42839a41cc4282d4356932620e54a31478e41872083902),(584,p 0x42839a41cc3a6ad431692e520e4c831478c41852082902),(250,p 0x42839a41cc366ad431692e520e4c831468a41852082902),(333,p 0x3dce16b588420318c)] ?_
  decide +kernel

theorem step63135 : Forces 17 181 14 [1,3,12,0,9,0,6,0,10,8,0,0,11,13,5,2] [] Required := by
  refine collision 8 10 13 15 18 ?_
  decide +kernel

theorem step40625 : Forces 17 181 13 [1,3,12,0,9,0,6,0,10,8,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step63129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63130⟩, True.intro⟩, step63131⟩, True.intro⟩, step63132⟩, True.intro⟩, True.intro⟩, step63133⟩, step63134⟩, True.intro⟩, step63135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40626 : Forces 17 181 13 [1,3,0,12,9,0,6,0,10,8,0,0,11,0,5,2] [] Required := by
  refine priced 10001 [(75,p 0x8507350ba6ad431692e5a0e54931441883c718838c2),(752,p 0x8507350ba6ad431692e520e4c8314398834518828c2),(226,p 0x42839a6d9316a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step40627 : Forces 17 181 13 [1,3,0,0,9,12,6,0,10,8,0,0,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step40628 : Forces 17 181 13 [1,3,0,0,9,0,6,12,10,8,0,0,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step40629 : Forces 17 181 13 [1,3,0,0,9,0,6,0,10,8,12,0,11,0,5,2] [] Required := by
  refine priced 10003 [(196,p 0x8507350a0c5906286b1264b41cb9462913c718838c2),(46,p 0x8507350a0c58e6286b125cb41ca92628f3c718838c2),(425,p 0x85073509cc58d62863125cb41c990628f2c518828c2),(288,p 0x2141cd3663164c941c78e628b24418820c2),(81,p 0x2141cd3663164c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step40630 : Forces 17 181 13 [1,3,0,0,9,0,6,0,10,8,0,12,11,0,5,2] [] Required := by
  refine priced 10007 [(101,p 0x85073483988505a86ad264c41cb9462913c718838c2),(50,p 0x850734839874d5a862d25ca41ca94628f34518828c2),(251,p 0x850734839874d5a862d25ca41c990628f34518828c2),(50,p 0x850734839874d5a862d25ca41c990628d2c518828c2),(453,p 0x850734839874d5a862d254a41c990628d2c518828c2),(50,p 0x85073483986cd5a862d254a41c990628d2c518828c2)] ?_
  decide +kernel

theorem step40631 : Forces 17 181 13 [1,3,0,0,9,0,6,0,10,8,0,0,11,12,5,2] [] Required := by
  refine priced 10003 [(84,p 0x2174d5a862d25cb41ca92628f34518828c2),(521,p 0x2174d5a862d25ca41c990628f34518828c2),(84,p 0x2174d5a862d25ca41c990628f2c518828c2),(21,p 0x216cc5a85ad254a41c990628f2c518828c2),(62,p 0x1d64c5a85ad254941c78e628b24418820c2),(230,p 0x1b64b5a85ad24c941c78e628b24418820c2),(188,p 0x1b64b5a85ad24c941c78e628b1c318818c2),(230,p 0x1b64b5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step20975 : Forces 17 181 12 [1,3,0,0,9,0,6,0,10,8,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step40624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40625⟩, step40626⟩, True.intro⟩, step40627⟩, True.intro⟩, step40628⟩, True.intro⟩, True.intro⟩, step40629⟩, step40630⟩, True.intro⟩, step40631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20976 : Forces 17 181 12 [1,3,0,0,9,0,6,0,10,8,0,0,0,11,5,2] [] Required := by
  refine collision 8 10 13 16 18 ?_
  decide +kernel

theorem step8698 : Forces 17 181 11 [1,3,0,0,9,0,6,0,10,8,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20969⟩, step20970⟩, True.intro⟩, step20971⟩, True.intro⟩, step20972⟩, True.intro⟩, True.intro⟩, step20973⟩, step20974⟩, step20975⟩, step20976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20977 : Forces 17 181 12 [1,3,0,0,9,0,6,0,0,8,10,0,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x21861418b1ac51964b41ca92628f34618830c2),(4,p 0x21861418b1ac5195cb41ca90628f34618830c2),(12,p 0x21861398b1ac5195ca41c990628f34518828c2),(8,p 0x2185b318b18c51754941c88e628b24418820c2),(4,p 0x10b6c98c59544841c78c62891c318818c2),(2,p 0x42d98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step40632 : Forces 17 181 13 [1,3,11,0,9,0,6,0,0,8,10,0,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628cb25a0e54931478c41862083102),(4,p 0x10c30a0c58d628cae5a0e54831478c41862083102),(12,p 0x10c309cc58d628cae520e4c831478c41852082902),(8,p 0x10c2d98c58c628baa4a0e44731458841842082102),(4,p 0x85b64c62caa2420e3c63142108),(2,p 0x216cc63099084063182108)] ?_
  decide +kernel

theorem step40633 : Forces 17 181 13 [1,3,11,12,9,0,6,0,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062c6b146592d072a498a1cc40c61863083182),(4,p 0x86185062c6b146572d072a418a1cc40c61863083182),(12,p 0x21861398b1ac5195ca41c99062873103186),(8,p 0x8616cc62c63145d5250722398a),(4,p 0x42db2631655121071e318a),(2,p 0x10b663184c8420318c)] ?_
  decide +kernel

theorem step40634 : Forces 17 181 13 [1,3,11,0,9,12,6,0,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step40635 : Forces 17 181 13 [1,3,11,0,9,0,6,12,0,8,10,0,0,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step40636 : Forces 17 181 13 [1,3,11,0,9,0,6,0,12,8,10,0,0,0,5,2] [] Required := by
  refine priced 9995 [(317,p 0x86185062c8314398932620e5ca31488e41872083902),(159,p 0x86184d62c6b1431892e5a0e4c831478a41852082902),(476,p 0x430b66316318a2a4a0e3c731458a41842082102),(159,p 0x85b318c1084073182108),(159,p 0x3a6b5a)] ?_
  decide +kernel

theorem step40637 : Forces 17 181 13 [1,3,11,0,9,0,6,0,0,8,10,12,0,0,5,2] [] Required := by
  refine priced 10001 [(485,p 0x86141ac20d5906a8db2620e54931488e41872083902),(98,p 0x86141ac1ad58d6a8cae520e44831468a41852082902),(97,p 0x4309cd60d6accaa520e44731458a41852082902),(97,p 0x2135ad2689083863182108),(485,p 0x39ce264210),(388,p 0x739c)] ?_
  decide +kernel

theorem step63136 : Forces 17 181 14 [1,3,11,0,9,0,6,0,0,8,10,0,12,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step63137 : Forces 17 181 14 [1,3,11,13,9,0,6,0,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step63138 : Forces 17 181 14 [1,3,11,0,9,13,6,0,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0x42839a85062c83146d92d0716830a41488e41872083902),(527,p 0x2139cd18c61544841c2108)] ?_
  decide +kernel

theorem step63139 : Forces 17 181 14 [1,3,11,0,9,0,6,13,0,8,10,0,12,0,5,2] [] Required := by
  refine priced 9997 [(275,p 0x42839a85062c83146cc4a0624e5ca31488e41872083902),(56,p 0x42839a84e62c6b1464b4a05a4e4c831478c41852082902),(55,p 0x42839a84e62c6b1464b4a05a4e4c831478a41852082902),(55,p 0x42839a84e62c6b1464b4a0524e4c831478a41852082902),(330,p 0x42839a74d62c6b145cb4a0524e44831468a41852082902),(634,p 0x839c318c1294863182108)] ?_
  decide +kernel

theorem step63140 : Forces 17 181 14 [1,3,11,0,9,0,6,0,13,8,10,0,12,0,5,2] [] Required := by
  refine priced 10000 [(318,p 0x42839a85062c83143589325a0e5ca31488e41872083902),(296,p 0x42839a84e62c6b1431892e5a0e4c831478a41852082902),(159,p 0x2141cd366b16318a2a520e44731458a41852082902),(45,p 0x2141cd366b16318a2a4a0e3c731458a41852082902),(1046,p 0x739c)] ?_
  decide +kernel

theorem step63141 : Forces 17 181 14 [1,3,11,0,9,0,6,0,0,8,10,13,12,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x42839a41cc20e58f728db2620e54931488e41872083902),(571,p 0x10a0e690730caa520e44831468a41852082902),(857,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step63142 : Forces 17 181 14 [1,3,11,0,9,0,6,0,0,8,10,0,12,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step40638 : Forces 17 181 13 [1,3,11,0,9,0,6,0,0,8,10,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step63136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63137⟩, True.intro⟩, step63138⟩, True.intro⟩, step63139⟩, step63140⟩, True.intro⟩, True.intro⟩, step63141⟩, True.intro⟩, step63142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40639 : Forces 17 181 13 [1,3,11,0,9,0,6,0,0,8,10,0,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63099084063182108)] ?_
  decide +kernel

theorem step20978 : Forces 17 181 12 [1,3,11,0,9,0,6,0,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step40632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40633⟩, True.intro⟩, step40634⟩, True.intro⟩, step40635⟩, step40636⟩, True.intro⟩, True.intro⟩, step40637⟩, step40638⟩, step40639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20979 : Forces 17 181 12 [1,3,0,11,9,0,6,0,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 10004 [(27,p 0x10c30a0c590628db2620e5cb314518844818840c2),(27,p 0x10c309cc58d628cae5a0e549314418844718838c2),(749,p 0x10c309cc58d628cae520e4c8314398834518828c2),(27,p 0x10c2e9ac58d628cae520e4c8314398834518828c2),(147,p 0x10c2d98c58c628cae520e44731439882c518828c2)] ?_
  decide +kernel

theorem step20980 : Forces 17 181 12 [1,3,0,0,9,11,6,0,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 137 [(2,p 0x10c30a0c590628eb25a0e2d0616829144718838c2),(2,p 0x10c30a0c590628eb25a0e2d061682913c718838c2),(2,p 0x10c30a0c58e628cae5a0e2d061482913c718838c2),(2,p 0x10c30a0c58d628cae5a0e290610828f34618830c2),(7,p 0x216cc63099084091c318818c2)] ?_
  decide +kernel

theorem step20981 : Forces 17 181 12 [1,3,0,0,9,0,6,11,0,8,10,0,0,0,5,2] [] Required := by
  refine priced 9999 [(296,p 0x10c30a0c590628d98940c49cb9462913c718838c2),(445,p 0x10c2f9ac58d628b96940a49c890628d2c518828c2),(148,p 0x10c2d98c58c628b94940949c88e628b24418820c2),(222,p 0x10b6631825290c63091c318818c2)] ?_
  decide +kernel

theorem step20982 : Forces 17 181 12 [1,3,0,0,9,0,6,0,11,8,10,0,0,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x10c30a0c590628731264c41cb9462913c718838c2),(1,p 0x8616cc62c631454941c78e628b2c418820c2),(1,p 0x8616cc62c631454941c78e628b24418820c2)] ?_
  decide +kernel

theorem step20983 : Forces 17 181 12 [1,3,0,0,9,0,6,0,0,8,10,11,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x10c2835841ab20d51b64c41cb9462913c718838c2),(1,p 0x10c2835839ab1ad5195cb41c990628f34518828c2),(1,p 0x10c2835835ab1ad5195ca41c890628f2c518828c2),(2,p 0x109ad69321080c63091c318818c2)] ?_
  decide +kernel

theorem step40640 : Forces 17 181 13 [1,3,0,0,9,0,6,0,0,8,10,0,11,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac51964b41ca92628f34618830c2),(4,p 0x10a0e6a1418b1ac5195cb41ca90628f34618830c2),(12,p 0x10a0e6a1398b1ac5195ca41c990628f34518828c2),(8,p 0x10a0e69b318b18c51754941c88e628b24418820c2),(4,p 0x10738c98c59544841c78c62891c318818c2),(2,p 0x41ce18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step63143 : Forces 17 181 14 [1,3,12,0,9,0,6,0,0,8,10,0,11,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628cb25a0e54931478c41862083102),(4,p 0x8507350a0c58d628cae5a0e54831478c41862083102),(12,p 0x85073509cc58d628cae520e4c831478c41852082902),(8,p 0x850734d98c58c628baa4a0e44731458841842082102),(4,p 0x839c64c62caa2420e3c63142108),(2,p 0x20e70c63099084063182108)] ?_
  decide +kernel

theorem step63144 : Forces 17 181 14 [1,3,12,13,9,0,6,0,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b146592d072a498a1cc40c61863083182),(4,p 0x42839a85062c6b146572d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b1ac5195ca41c99062873103186),(8,p 0x42839a6cc62c63145d5250722398a),(4,p 0x41ce32631655121071e318a),(2,p 0x1073863184c8420318c)] ?_
  decide +kernel

theorem step63145 : Forces 17 181 14 [1,3,12,0,9,13,6,0,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 9998 [(526,p 0x42839a85062c83146d92d0716830a41488e41872083902),(527,p 0x2139cd18c61544841c2108)] ?_
  decide +kernel

theorem step63146 : Forces 17 181 14 [1,3,12,0,9,0,6,13,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 10002 [(189,p 0x42839a85062c83146cc4a05a4e5ca31488e41872083902),(566,p 0x42839a84e62c6b145cb4a05a4e4c831478a41852082902),(188,p 0x42839a6cd62c63145ca4a04a4e44831458a41842082102),(378,p 0x739c)] ?_
  decide +kernel

theorem step63147 : Forces 17 181 14 [1,3,12,0,9,0,6,0,13,8,10,0,11,0,5,2] [] Required := by
  refine priced 9997 [(251,p 0x42839a85062c83143589325a0e5ca31488e41872083902),(352,p 0x42839a84e62c6b1431892e5a0e4c831478a41852082902),(251,p 0x2141cd366316318a2a4a0e3c731458841842082102),(176,p 0x10a0e69b318b26420e3c731458841842082102),(25,p 0x42839a6cc62c990838f1cc5162106)] ?_
  decide +kernel

theorem step63148 : Forces 17 181 14 [1,3,12,0,9,0,6,0,0,8,10,13,11,0,5,2] [] Required := by
  refine priced 10002 [(286,p 0x42839a41cc20e58f728db2620e54931488e41872083902),(571,p 0x10a0e690730caa520e44831468a41852082902),(857,p 0x739c4c8420318c)] ?_
  decide +kernel

theorem step63149 : Forces 17 181 14 [1,3,12,0,9,0,6,0,0,8,10,0,11,13,5,2] [] Required := by
  refine collision 9 11 13 15 18 ?_
  decide +kernel

theorem step40641 : Forces 17 181 13 [1,3,12,0,9,0,6,0,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step63143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63144⟩, True.intro⟩, step63145⟩, True.intro⟩, step63146⟩, step63147⟩, True.intro⟩, True.intro⟩, step63148⟩, True.intro⟩, step63149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40642 : Forces 17 181 13 [1,3,0,12,9,0,6,0,0,8,10,0,11,0,5,2] [] Required := by
  refine priced 294 [(2,p 0x85073509cc58d628cae5a0e549314418834618830c2),(21,p 0x85073509cc58d628cae520e4c8314398834518828c2),(2,p 0x85073509ac58d628bae520e4c8314398834518828c2),(1,p 0x850734d98c58c628baa4a0e448314398834518828c2),(4,p 0x42839a6cc62c63145d5250722398a24418820c2),(1,p 0x2141cd3663165d3250722398a24418820c2)] ?_
  decide +kernel

theorem step40643 : Forces 17 181 13 [1,3,0,0,9,12,6,0,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step40644 : Forces 17 181 13 [1,3,0,0,9,0,6,12,0,8,10,0,11,0,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step40645 : Forces 17 181 13 [1,3,0,0,9,0,6,0,12,8,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(196,p 0x8507350a0c5906286b1264b41cb9462913c718838c2),(46,p 0x8507350a0c58e6286b125cb41ca92628f3c718838c2),(425,p 0x85073509cc58d62863125cb41c990628f2c518828c2),(288,p 0x2141cd3663164c941c78e628b24418820c2),(81,p 0x2141cd3663164c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step40646 : Forces 17 181 13 [1,3,0,0,9,0,6,0,0,8,10,12,11,0,5,2] [] Required := by
  refine priced 10003 [(135,p 0x850734839841cb20e51b64c41cb9262913c718838c2),(62,p 0x850734839841cb1ee51b64c41ca92628f3c718838c2),(37,p 0x42839a41cc20e5995cb41c992628f3c518828c2),(160,p 0x42839a41cc1ee5995cb41c990628f34518828c2),(258,p 0x2141cd20e61954a41c990628f2c518828c2),(123,p 0x10a0e69754941c88e628b2c418820c2),(111,p 0x10a0e69754941c88e628b24418820c2),(61,p 0x10a0e6974c941c88e628b24418820c2),(62,p 0x10a0e6974c941c78e628b24418820c2),(24,p 0x839c55121070e63091c318818c2),(123,p 0x20e71344841c398c1c318818c2),(13,p 0x18c6)] ?_
  decide +kernel

theorem step40647 : Forces 17 181 13 [1,3,0,0,9,0,6,0,0,8,10,0,11,12,5,2] [] Required := by
  refine priced 25 [(1,p 0x213d8b1ac5195cb41c990628f34518828c2),(1,p 0x21398b1ac5195ca41c990628f2c518828c2),(2,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step20984 : Forces 17 181 12 [1,3,0,0,9,0,6,0,0,8,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step40640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40641⟩, step40642⟩, True.intro⟩, step40643⟩, True.intro⟩, step40644⟩, step40645⟩, True.intro⟩, True.intro⟩, step40646⟩, True.intro⟩, step40647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20985 : Forces 17 181 12 [1,3,0,0,9,0,6,0,0,8,10,0,0,11,5,2] [] Required := by
  refine collision 9 11 13 16 18 ?_
  decide +kernel

theorem step8699 : Forces 17 181 11 [1,3,0,0,9,0,6,0,0,8,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step20977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20978⟩, step20979⟩, True.intro⟩, step20980⟩, True.intro⟩, step20981⟩, step20982⟩, True.intro⟩, True.intro⟩, step20983⟩, step20984⟩, step20985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8700 : Forces 17 181 11 [1,3,0,0,9,0,6,0,0,8,0,10,0,0,5,2] [] Required := by
  refine priced 10005 [(332,p 0x218506b10a0b51b64c41ca9462913c718838c2),(95,p 0x218506b0d9ab5195ca41c990628f2c518828c2),(189,p 0x218506b0d98b5195ca41c990628d2c518828c2),(190,p 0x218506b0d98b51954a41c890628d2c518828c2),(758,p 0xe73818c6)] ?_
  decide +kernel

end Pure17L181
