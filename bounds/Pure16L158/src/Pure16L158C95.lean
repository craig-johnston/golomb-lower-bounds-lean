import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7815 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41ca92628f34618830c2),(4,p 0x3ef9ab5195ca41c990628f34518828c2),(4,p 0x3ec96b51754941c88e628b24418820c2),(2,p 0xc96b59321080c63091c318818c2)] ?_
  decide +kernel

theorem step7816 : Forces 16 158 12 [1,3,11,0,10,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step7817 : Forces 16 158 12 [1,3,0,11,10,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(155,p 0x1f7cf5a8dae5a0e54931441883c718838c2),(620,p 0x1f7cd5a8bae520e4c831439882c518828c2),(233,p 0x1f6cc5a8baa520e44731439882c518828c2),(77,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step7818 : Forces 16 158 12 [1,3,0,0,10,11,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(666,p 0x1b2d6b2a890838b1c318818c2)] ?_
  decide +kernel

theorem step7819 : Forces 16 158 12 [1,3,0,0,10,0,6,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f7cd5a8b96940a49c990628f2c518828c2),(834,p 0xdae5ad45494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step13496 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13497 : Forces 16 158 13 [1,3,12,0,10,0,6,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13498 : Forces 16 158 13 [1,3,0,12,10,0,6,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(155,p 0xfbe7ad435692e5a0e54931441883c718838c2),(620,p 0xfbe6ad42d692e520e4c831439882c518828c2),(233,p 0xfb662d42d692a520e44731439882c518828c2),(77,p 0x5ad6)] ?_
  decide +kernel

theorem step13499 : Forces 16 158 13 [1,3,0,0,10,12,6,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(456,p 0xfbe7ad439692e5a0e29061482913c718838c2),(57,p 0xfbe7ad435692e520e290612828f2c518828c2),(228,p 0x1f64b5a8990838b1c318818c2),(570,p 0x1b5cb5a8990838b1c318818c2),(85,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13500 : Forces 16 158 13 [1,3,0,0,10,0,6,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(159,p 0xfbe7ad4356916b40b59ca92628f34618830c2),(158,p 0xfbe7ad4316916b40b59ca92628f2c518828c2),(318,p 0xfba62d42d6916b40b59c990628f2c518828c2),(635,p 0x3ec96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step13501 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(417,p 0xf9ec58e62863125ca41c990628f2c518828c2),(416,p 0x7cf62c6b145ca41c990628f2c518828c2),(834,p 0x631844841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step13502 : Forces 16 158 13 [1,3,0,0,10,0,6,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step7820 : Forces 16 158 12 [1,3,0,0,10,0,6,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13497⟩, step13498⟩, True.intro⟩, step13499⟩, True.intro⟩, step13500⟩, True.intro⟩, True.intro⟩, step13501⟩, step13502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7821 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac5195ca41c990628f2c518828c2),(834,p 0x18c61544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step7822 : Forces 16 158 12 [1,3,0,0,10,0,6,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 10001 [(784,p 0xf9ab51954a41c890628f2c518828c2),(196,p 0xc96b51754941c88e628b24418820c2),(393,p 0xc96b5154c941c88e628b1c318818c2),(196,p 0x16b5954c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step3510 : Forces 16 158 11 [1,3,0,0,10,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step7815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7816⟩, step7817⟩, True.intro⟩, step7818⟩, True.intro⟩, step7819⟩, step7820⟩, True.intro⟩, step7821⟩, step7822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7823 : Forces 16 158 12 [1,3,0,0,0,10,6,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41c520c4cf34618830c2),(4,p 0x3ef9ab5195ca41c4a0c44f34518828c2),(4,p 0x3ec96b51754941c420c3cb24418820c2),(2,p 0x192d6b2642102c91c318818c2)] ?_
  decide +kernel

theorem step7824 : Forces 16 158 12 [1,3,11,0,0,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step13503 : Forces 16 158 13 [1,3,0,11,0,10,6,0,0,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8cae5a0e290626394834618830c2),(4,p 0x1f7cd5a8cae520e250622394834518828c2),(4,p 0x1f64b5a8baa4a0e21061e294824418820c2),(2,p 0x325ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step13504 : Forces 16 158 13 [1,3,12,11,0,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13505 : Forces 16 158 13 [1,3,0,11,12,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(267,p 0x7df3d6a32b96838a4184a0a3c618830c2),(400,p 0x7df356a32b948389418420a2c518828c2),(133,p 0x3ec96b51754941c420c2c418820c2),(133,p 0x3ec96b51754941c420c24418820c2),(134,p 0x3ec96b5174c941c420c24418820c2),(133,p 0x195cb5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step13506 : Forces 16 158 13 [1,3,0,11,0,10,6,12,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(156,p 0xfbe7ad464b4a05a4e29262641483c718838c2),(391,p 0xfbe7ad464b4a05a4e292622414834518828c2),(156,p 0x7d92d6a2e525025271e314824418820c2),(235,p 0x7d92d6a2e525025271e294824418820c2),(156,p 0x7d92d6a2a525025271e294824418820c2),(156,p 0x32b96b5094a4294a1c318818c2)] ?_
  decide +kernel

theorem step13507 : Forces 16 158 13 [1,3,0,11,0,10,6,0,12,9,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0xfbe7ad43d692e5a0e2d062641483c718838c2),(2,p 0xfb65ad42d692a4a0e21061e314824418820c2),(1,p 0xfb25ad42d692a4a0e21061e314824418820c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step13508 : Forces 16 158 13 [1,3,0,11,0,10,6,0,0,9,12,0,8,5,2] [] Required := by
  refine priced 10002 [(131,p 0xf9ec58f628dae5a0e29062241483c618830c2),(196,p 0xf9ec58f628cae5a0e29062241483c618830c2),(131,p 0xf9ec58f628cae5a0e290622394834618830c2),(261,p 0xf9ec58f628cae5a0e290622394834518828c2),(523,p 0x18c61544841c294a1c318818c2),(196,p 0x4a52)] ?_
  decide +kernel

theorem step13509 : Forces 16 158 13 [1,3,0,11,0,10,6,0,0,9,0,12,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cc5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step7825 : Forces 16 158 12 [1,3,0,11,0,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13504⟩, True.intro⟩, step13505⟩, True.intro⟩, True.intro⟩, step13506⟩, step13507⟩, True.intro⟩, step13508⟩, step13509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7826 : Forces 16 158 12 [1,3,0,0,11,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1f7cf5a8cae5a0e290612828f34618830c2),(666,p 0x1b2d6b2a890838b1c318818c2)] ?_
  decide +kernel

theorem step7827 : Forces 16 158 12 [1,3,0,0,0,10,6,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5894a459218c6)] ?_
  decide +kernel

theorem step13510 : Forces 16 158 13 [1,3,0,0,0,10,6,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41c520c4cf34618830c2),(4,p 0x1f7cd5a862d25ca41c4a0c44f34518828c2),(4,p 0x1f64b5a85ad254941c420c3cb24418820c2),(2,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step13511 : Forces 16 158 13 [1,3,12,0,0,10,6,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13512 : Forces 16 158 13 [1,3,0,12,0,10,6,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 33 [(1,p 0xfbe7ad43d692e5a0e2d062641483c718838c2),(2,p 0xfb65ad42d692a4a0e21061e314824418820c2),(1,p 0xfb25ad42d692a4a0e21061e314824418820c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step13513 : Forces 16 158 13 [1,3,0,0,12,10,6,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(456,p 0xfbe7ad439692e5a0e29061482913c718838c2),(57,p 0xfbe7ad435692e520e290612828f2c518828c2),(228,p 0x1f64b5a8990838b1c318818c2),(570,p 0x1b5cb5a8990838b1c318818c2),(85,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13514 : Forces 16 158 13 [1,3,0,0,0,10,6,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df3d6a18b48b5a05ace4cf34618830c2),(4,p 0x3ef9ab50c5a45ad044f34518828c2),(4,p 0x1f64b5a85ad23cb24418820c2),(2,p 0x325ad62c91c318818c2)] ?_
  decide +kernel

theorem step13515 : Forces 16 158 13 [1,3,0,0,0,10,6,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step13516 : Forces 16 158 13 [1,3,0,0,0,10,6,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step7828 : Forces 16 158 12 [1,3,0,0,0,10,6,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13511⟩, step13512⟩, step13513⟩, True.intro⟩, True.intro⟩, step13514⟩, True.intro⟩, True.intro⟩, step13515⟩, step13516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7829 : Forces 16 158 12 [1,3,0,0,0,10,6,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 9997 [(217,p 0x1f3d8b1ec51f64b41c5a0c4d13c718838c2),(218,p 0x1f3d8b1ec5195cb41c520c4cf34618830c2),(217,p 0x1f3d8b1ec5195cb41c520c44f34518828c2),(435,p 0xc6309a2420e2c91c318818c2),(217,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step7830 : Forces 16 158 12 [1,3,0,0,0,10,6,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 9997 [(89,p 0xf9eb51f64b41c520c5513c718838c2),(298,p 0xd98b51754a41c4a0c44f24418820c2),(863,p 0xd98b5174c941c420c3cd24418820c2),(208,p 0xc96b5154c941c420c3cb24318818c2),(60,p 0x64b5a8aa2420e3cb24318818c2),(208,p 0x64b5a8aa2420e3cb1c318818c2)] ?_
  decide +kernel

theorem step3511 : Forces 16 158 11 [1,3,0,0,0,10,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step7823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7824⟩, step7825⟩, step7826⟩, True.intro⟩, True.intro⟩, step7827⟩, step7828⟩, True.intro⟩, step7829⟩, step7830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3512 : Forces 16 158 11 [1,3,0,0,0,0,6,10,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(125,p 0x3ef9eb5192d281693954d134618830c2),(42,p 0x3ef9eb5192d2816939544f2c518828c2),(625,p 0x3ef9ab5172d2814939344f2c518828c2),(250,p 0x3ec96b51529281293913cb24418820c2),(333,p 0x195cb5a8a92940f2c91c318818c2)] ?_
  decide +kernel

theorem step7831 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,9,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb50c5a4b9683954cf34618830c2),(4,p 0x3ef9ab50c5a4b94839344f34518828c2),(4,p 0x3ec96b50b5a4a9283913cb24418820c2),(2,p 0x192d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7832 : Forces 16 158 12 [1,3,11,0,0,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step13517 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step13518 : Forces 16 158 13 [1,3,12,11,0,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20410 : Forces 16 158 15 [1,3,0,11,12,0,6,0,10,9,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step20411 : Forces 16 158 15 [1,3,14,11,12,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x7d92d6a16b49525071e398a),(1666,p 0xc96b588420398c)] ?_
  decide +kernel

theorem step20412 : Forces 16 158 15 [1,3,0,11,12,14,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 51 [(2,p 0x7df3d6a1cb4972d0714830941442083c718838c2),(1,p 0x3ef9ab50c5a4b94838a418420a2c518828c2),(2,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step20413 : Forces 16 158 15 [1,3,0,11,12,0,6,14,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x7df356a18b48b5a05ace54831439882c518828c2),(476,p 0x1f64b5a85ad2447314318824418820c2),(477,p 0xfb25ad42d6922398a24418820c2),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step20414 : Forces 16 158 15 [1,3,0,11,12,0,6,0,10,9,14,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step20415 : Forces 16 158 15 [1,3,0,11,12,0,6,0,10,9,0,14,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e6ad431692a520e4c831439882c518828c2),(417,p 0x192d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step18133 : Forces 16 158 14 [1,3,0,11,12,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20411⟩, True.intro⟩, True.intro⟩, step20412⟩, True.intro⟩, step20413⟩, True.intro⟩, True.intro⟩, step20414⟩, step20415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13519 : Forces 16 158 13 [1,3,0,11,12,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18133
  decide +kernel

theorem step20416 : Forces 16 158 15 [1,3,0,11,0,12,6,0,10,9,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step20417 : Forces 16 158 15 [1,3,14,11,0,12,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step20418 : Forces 16 158 15 [1,3,0,11,14,12,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 51 [(2,p 0x7df3d6a1cb4972d0714830941442083c718838c2),(1,p 0x3ef9ab50c5a4b94838a418420a2c518828c2),(2,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step20419 : Forces 16 158 15 [1,3,0,11,0,12,6,14,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0xfb662d42d691e394824418820c2),(416,p 0xfb662d42d691e314824418820c2),(417,p 0xfb25ad42d691e314824418820c2),(417,p 0xfb25ad42d691e294824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step24299 : Forces 16 158 17 [1,3,0,11,0,12,6,0,10,9,14,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24300 : Forces 16 158 17 [1,3,16,11,0,12,6,0,10,9,14,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step24301 : Forces 16 158 17 [1,3,0,11,16,12,6,0,10,9,14,0,8,5,2] [] Required := by
  refine priced 9996 [(111,p 0x3e7b163d8a1ec4992d0716830a4144a083c718838c2),(333,p 0x3e7b163d8a1ec4972d0714830941442083c718838c2),(556,p 0x3e631654941c420c24418820c2)] ?_
  decide +kernel

theorem step24302 : Forces 16 158 17 [1,3,0,11,0,12,6,16,10,9,14,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x7cf62c7b14318926414834618830c2),(667,p 0x1f358b1e314824418820c2),(333,p 0x1f318b1e314824418820c2)] ?_
  decide +kernel

theorem step24303 : Forces 16 158 17 [1,3,0,11,0,12,6,0,10,9,14,16,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step22472 : Forces 16 158 16 [1,3,0,11,0,12,6,0,10,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step24299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24300⟩, True.intro⟩, step24301⟩, True.intro⟩, True.intro⟩, step24302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20420 : Forces 16 158 15 [1,3,0,11,0,12,6,0,10,9,14,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22472
  decide +kernel

theorem step20421 : Forces 16 158 15 [1,3,0,11,0,12,6,0,10,9,0,14,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x3e6ad431692a520e25061e39482c518828c2),(1,p 0x3e6ad431692a520e25061e39482c418820c2),(4,p 0x365ad42d692a4a0e21061e314824418820c2),(4,p 0x294a)] ?_
  decide +kernel

theorem step18134 : Forces 16 158 14 [1,3,0,11,0,12,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20417⟩, True.intro⟩, step20418⟩, True.intro⟩, True.intro⟩, step20419⟩, True.intro⟩, True.intro⟩, step20420⟩, step20421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13520 : Forces 16 158 13 [1,3,0,11,0,12,6,0,10,9,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18134
  decide +kernel

theorem step13521 : Forces 16 158 13 [1,3,0,11,0,0,6,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0xfbe72d4316916b40b59caa641482c518828c2),(1111,p 0x3ec96b50b5a489e294824418820c2),(741,p 0xb5ac294a)] ?_
  decide +kernel

theorem step20422 : Forces 16 158 15 [1,3,0,11,0,0,6,0,10,9,12,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step20423 : Forces 16 158 15 [1,3,14,11,0,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x631821081a294a)] ?_
  decide +kernel

theorem step24304 : Forces 16 158 17 [1,3,0,11,14,0,6,0,10,9,12,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step24305 : Forces 16 158 17 [1,3,16,11,14,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step25636 : Forces 16 158 18 [1,3,0,11,14,16,6,0,10,9,12,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25637 : Forces 16 158 18 [1,3,17,11,14,16,6,0,10,9,12,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step25638 : Forces 16 158 18 [1,3,0,11,14,16,6,17,10,9,12,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step25639 : Forces 16 158 18 [1,3,0,11,14,16,6,0,10,9,12,17,8,5,2] [] Required := by
  refine collision 4 6 11 14 30 ?_
  decide +kernel

theorem step24306 : Forces 16 158 17 [1,3,0,11,14,16,6,0,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step25636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25638⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24307 : Forces 16 158 17 [1,3,0,11,14,0,6,16,10,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(714,p 0xf9ec58f6286312548314398834518828c2),(715,p 0xc630398c1c318818c2),(714,p 0x631818c6)] ?_
  decide +kernel

theorem step24308 : Forces 16 158 17 [1,3,0,11,14,0,6,0,10,9,12,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step22473 : Forces 16 158 16 [1,3,0,11,14,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step24304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24305⟩, True.intro⟩, True.intro⟩, step24306⟩, True.intro⟩, step24307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20424 : Forces 16 158 15 [1,3,0,11,14,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22473
  decide +kernel

theorem step20425 : Forces 16 158 15 [1,3,0,11,0,14,6,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 10004 [(690,p 0x7cf62c7b1431892e5a0e290622394834518828c2),(689,p 0x631844841c294a1c318818c2),(345,p 0x18c608420294a1c318818c2),(1379,p 0x294a)] ?_
  decide +kernel

theorem step20426 : Forces 16 158 15 [1,3,0,11,0,0,6,14,10,9,12,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0xf9ec58c6289a239482c518828c2),(1,p 0x7cc62c89e294824418820c2)] ?_
  decide +kernel

theorem step20427 : Forces 16 158 15 [1,3,0,11,0,0,6,0,10,9,12,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41caa6394834618830c2),(4,p 0x5ca41c9a2394834518828c2),(4,p 0x54941c89e294824418820c2),(2,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step18135 : Forces 16 158 14 [1,3,0,11,0,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step20422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20423⟩, True.intro⟩, step20424⟩, step20425⟩, True.intro⟩, step20426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13522 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18135
  decide +kernel

theorem step13523 : Forces 16 158 13 [1,3,0,11,0,0,6,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 10004 [(143,p 0x7cf5a862d25cb41caa6394834618830c2),(286,p 0x7cd5a862d254a41c99e39482c518828c2),(571,p 0x6cc5a85ad254a41c89e39482c418820c2),(286,p 0x6cc5a85ad254941c89e314824418820c2)] ?_
  decide +kernel

theorem step7833 : Forces 16 158 12 [1,3,0,11,0,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13518⟩, True.intro⟩, step13519⟩, step13520⟩, True.intro⟩, step13521⟩, True.intro⟩, True.intro⟩, step13522⟩, step13523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13524 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41ca92628f34618830c2),(4,p 0x1f7cd5a862d25ca41c990628f34518828c2),(4,p 0x1f64b5a85ad254941c88e628b24418820c2),(2,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step13525 : Forces 16 158 13 [1,3,12,0,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20428 : Forces 16 158 15 [1,3,0,12,11,0,6,0,10,9,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e549314398834618830c2),(4,p 0xfbe6ad431692e520e4c8314398834518828c2),(4,p 0x7d92d6a16b495250722398a24418820c2),(2,p 0xc96b588420318c1c318818c2)] ?_
  decide +kernel

theorem step20429 : Forces 16 158 15 [1,3,14,12,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x7d92d6a16b49525071e398a),(1666,p 0xc96b588420398c)] ?_
  decide +kernel

theorem step20430 : Forces 16 158 15 [1,3,0,12,11,14,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 51 [(2,p 0x7df3d6a1cb4972d0714830941442083c718838c2),(1,p 0x3ef9ab50c5a4b94838a418420a2c518828c2),(2,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step20431 : Forces 16 158 15 [1,3,0,12,11,0,6,14,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(476,p 0x7df356a18b48b5a05ace54831439882c518828c2),(476,p 0x1f64b5a85ad2447314318824418820c2),(477,p 0xfb25ad42d6922398a24418820c2),(476,p 0x5ad6)] ?_
  decide +kernel

theorem step20432 : Forces 16 158 15 [1,3,0,12,11,0,6,0,10,9,14,0,8,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step20433 : Forces 16 158 15 [1,3,0,12,11,0,6,0,10,9,0,14,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e6ad431692a520e4c831439882c518828c2),(417,p 0x192d6a16b495250722398a24418820c2)] ?_
  decide +kernel

theorem step18136 : Forces 16 158 14 [1,3,0,12,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20429⟩, True.intro⟩, True.intro⟩, step20430⟩, True.intro⟩, step20431⟩, True.intro⟩, True.intro⟩, step20432⟩, step20433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13526 : Forces 16 158 13 [1,3,0,12,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18136
  decide +kernel

theorem step13527 : Forces 16 158 13 [1,3,0,0,11,12,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(456,p 0xfbe7ad439692e5a0e29061482913c718838c2),(57,p 0xfbe7ad435692e520e290612828f2c518828c2),(228,p 0x1f64b5a8990838b1c318818c2),(570,p 0x1b5cb5a8990838b1c318818c2),(85,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13528 : Forces 16 158 13 [1,3,0,0,11,0,6,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(159,p 0xfbe7ad4356916b40b59ca92628f34618830c2),(158,p 0xfbe7ad4316916b40b59ca92628f2c518828c2),(318,p 0xfba62d42d6916b40b59c990628f2c518828c2),(635,p 0x3ec96b50b5a488e628b24418820c2)] ?_
  decide +kernel

theorem step13529 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 10001 [(76,p 0xf9ec58f6287b1264b41cb9462913c718838c2),(151,p 0xf9ec58f6287b125cb41ca9262913c718838c2),(455,p 0xf9ec58e62863125cb41c990628f2c518828c2),(757,p 0x18c61121070e630b1c318818c2),(76,p 0x631821080e63091c318818c2)] ?_
  decide +kernel

theorem step13530 : Forces 16 158 13 [1,3,0,0,11,0,6,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 9999 [(444,p 0x7cf5a862d254a41c990628f2c518828c2),(667,p 0x64b5a85ad254941c88e628b24418820c2),(667,p 0x325ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step7834 : Forces 16 158 12 [1,3,0,0,11,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13525⟩, step13526⟩, True.intro⟩, step13527⟩, True.intro⟩, step13528⟩, True.intro⟩, True.intro⟩, step13529⟩, step13530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13531 : Forces 16 158 13 [1,3,0,0,0,11,6,0,10,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41c520c4cf34618830c2),(4,p 0x1f7cd5a862d25ca41c4a0c44f34518828c2),(4,p 0x1f64b5a85ad254941c420c3cb24418820c2),(2,p 0x64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step13532 : Forces 16 158 13 [1,3,12,0,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20434 : Forces 16 158 15 [1,3,0,12,0,11,6,0,10,9,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step20435 : Forces 16 158 15 [1,3,14,12,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step20436 : Forces 16 158 15 [1,3,0,12,14,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 51 [(2,p 0x7df3d6a1cb4972d0714830941442083c718838c2),(1,p 0x3ef9ab50c5a4b94838a418420a2c518828c2),(2,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step20437 : Forces 16 158 15 [1,3,0,12,0,11,6,14,10,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0xfb662d42d691e394824418820c2),(416,p 0xfb662d42d691e314824418820c2),(417,p 0xfb25ad42d691e314824418820c2),(417,p 0xfb25ad42d691e294824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step24309 : Forces 16 158 17 [1,3,0,12,0,11,6,0,10,9,14,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24310 : Forces 16 158 17 [1,3,16,12,0,11,6,0,10,9,14,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step24311 : Forces 16 158 17 [1,3,0,12,16,11,6,0,10,9,14,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step24312 : Forces 16 158 17 [1,3,0,12,0,11,6,16,10,9,14,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step24313 : Forces 16 158 17 [1,3,0,12,0,11,6,0,10,9,14,16,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step22474 : Forces 16 158 16 [1,3,0,12,0,11,6,0,10,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step24309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24310⟩, True.intro⟩, step24311⟩, True.intro⟩, True.intro⟩, step24312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20438 : Forces 16 158 15 [1,3,0,12,0,11,6,0,10,9,14,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22474
  decide +kernel

theorem step20439 : Forces 16 158 15 [1,3,0,12,0,11,6,0,10,9,0,14,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x3e6ad431692a520e25061e39482c518828c2),(1,p 0x3e6ad431692a520e25061e39482c418820c2),(4,p 0x365ad42d692a4a0e21061e314824418820c2),(4,p 0x294a)] ?_
  decide +kernel

theorem step18137 : Forces 16 158 14 [1,3,0,12,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20435⟩, True.intro⟩, step20436⟩, True.intro⟩, True.intro⟩, step20437⟩, True.intro⟩, True.intro⟩, step20438⟩, step20439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13533 : Forces 16 158 13 [1,3,0,12,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18137
  decide +kernel

theorem step13534 : Forces 16 158 13 [1,3,0,0,12,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine priced 10003 [(456,p 0xfbe7ad439692e5a0e29061482913c718838c2),(57,p 0xfbe7ad435692e520e290612828f2c518828c2),(228,p 0x1f64b5a8990838b1c318818c2),(570,p 0x1b5cb5a8990838b1c318818c2),(85,p 0x192d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13535 : Forces 16 158 13 [1,3,0,0,0,11,6,12,10,9,0,0,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7df3d6a18b48b5a05ace4cf34618830c2),(4,p 0x3ef9ab50c5a45ad044f34518828c2),(4,p 0x1f64b5a85ad23cb24418820c2),(2,p 0x325ad62c91c318818c2)] ?_
  decide +kernel

theorem step13536 : Forces 16 158 13 [1,3,0,0,0,11,6,0,10,9,12,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step13537 : Forces 16 158 13 [1,3,0,0,0,11,6,0,10,9,0,12,8,5,2] [] Required := by
  refine priced 10000 [(173,p 0x7cf5a86ad25cb41c520c44f34618830c2),(58,p 0x7ce5a862d25ca41c4a0c44f34518828c2),(174,p 0x7cd5a862d25ca41c4a0c44f34518828c2),(173,p 0x7cd5a85ad25ca41c4a0c44f2c518828c2),(405,p 0x6cb5a85ad254941c420c3cd24418820c2),(404,p 0x172d6a26420e34b1c318818c2),(87,p 0xb5ac42102c91c318818c2),(144,p 0x16b58842059218c6)] ?_
  decide +kernel

theorem step7835 : Forces 16 158 12 [1,3,0,0,0,11,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13532⟩, step13533⟩, step13534⟩, True.intro⟩, True.intro⟩, step13535⟩, True.intro⟩, True.intro⟩, step13536⟩, step13537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7836 : Forces 16 158 12 [1,3,0,0,0,0,6,11,10,9,0,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x7d92d6a16b4913cb24418820c2),(1,p 0x7d92d6a16b4913cb24318818c2),(2,p 0x2d6b162108)] ?_
  decide +kernel

theorem step7837 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(834,p 0x318c10840f2c91c318818c2),(833,p 0x6962108)] ?_
  decide +kernel

theorem step7838 : Forces 16 158 12 [1,3,0,0,0,0,6,0,10,9,0,11,8,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step3513 : Forces 16 158 11 [1,3,0,0,0,0,6,0,10,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step7831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7832⟩, step7833⟩, step7834⟩, step7835⟩, True.intro⟩, step7836⟩, True.intro⟩, True.intro⟩, step7837⟩, step7838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3514 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,9,10,0,8,5,2] [] Required := by
  refine priced 9999 [(104,p 0x3e7b163d8a3ab9683954d13c718838c2),(155,p 0x3e7b163d8a32b96839544f34618830c2),(207,p 0x3e7b163d8a32b96839544f34518828c2),(156,p 0x3e7b163d8a32b96839344f34518828c2),(103,p 0x3e7b16358a2eb96839344f2c518828c2),(415,p 0x318c2a890838f2cb1c318818c2),(259,p 0x318c2a890838f2c91c318818c2)] ?_
  decide +kernel

theorem step3515 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,9,0,10,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0x1f396a32a94839344f2c518828c2),(833,p 0x1b316a2ea9283913cd24418820c2),(417,p 0x2d6b2a890838f34b1c318818c2),(416,p 0x94a4294a)] ?_
  decide +kernel

end Pure16L158
