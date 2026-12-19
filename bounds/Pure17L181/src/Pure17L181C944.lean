import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87890 : Forces 17 181 15 [1,3,0,0,0,8,0,0,10,0,9,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524cae51cc4cf34618830c2),(4,p 0x8506b083566cc524bae51cc44f34618830c2),(12,p 0x8506b073566cc524baa49cc44f34518828c2),(8,p 0x426b5864b524aa641cc3cb24418820c2),(4,p 0x6b5a5ca5248a239cc3491c318818c2),(2,p 0x6b5a294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step87891 : Forces 17 181 15 [1,3,14,0,0,8,0,0,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5111ce7162108)] ?_
  decide +kernel

theorem step87892 : Forces 17 181 15 [1,3,0,14,0,8,0,0,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x42835841ab36629265528e622394834618830c2),(1,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step87893 : Forces 17 181 15 [1,3,0,0,14,8,0,0,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x42835841ab36629265728e612728f34618830c2),(371,p 0x42835841ab3662925d728e610728f34618830c2),(370,p 0x1ad68a52888e73891c318818c2)] ?_
  decide +kernel

theorem step108450 : Forces 17 181 16 [1,3,0,0,0,8,14,0,10,0,9,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step108451 : Forces 17 181 16 [1,3,15,0,0,8,14,0,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step136703 : Forces 17 181 17 [1,3,0,15,0,8,14,0,10,0,9,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step136704 : Forces 17 181 17 [1,3,16,15,0,8,14,0,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a508420294a)] ?_
  decide +kernel

theorem step136705 : Forces 17 181 17 [1,3,0,15,16,8,14,0,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 9995 [(526,p 0x8506b083566cc524b96838a4184a0a34618830c2),(263,p 0x8506b0835664c524b948389418420a34618830c2),(527,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step160954 : Forces 17 181 18 [1,3,0,15,0,8,14,16,10,0,9,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step160955 : Forces 17 181 18 [1,3,17,15,0,8,14,16,10,0,9,12,0,6,5,2] [] Required := by
  refine collision 0 3 10 12 21 ?_
  decide +kernel

theorem step160956 : Forces 17 181 18 [1,3,0,15,17,8,14,16,10,0,9,12,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 40 ?_
  decide +kernel

theorem step160957 : Forces 17 181 18 [1,3,0,15,0,8,14,16,10,17,9,12,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step160958 : Forces 17 181 18 [1,3,0,15,0,8,14,16,10,0,9,12,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step136706 : Forces 17 181 17 [1,3,0,15,0,8,14,16,10,0,9,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step160954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160955⟩, True.intro⟩, step160956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160957⟩, True.intro⟩, True.intro⟩, step160958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136707 : Forces 17 181 17 [1,3,0,15,0,8,14,0,10,16,9,12,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x8506b0835639aa325a0e290626394834618830c2),(2,p 0x8506b0835639aa325a0e290622394834618830c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step136708 : Forces 17 181 17 [1,3,0,15,0,8,14,0,10,0,9,12,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108452 : Forces 17 181 16 [1,3,0,15,0,8,14,0,10,0,9,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step136703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136704⟩, True.intro⟩, step136705⟩, True.intro⟩, True.intro⟩, step136706⟩, True.intro⟩, step136707⟩, True.intro⟩, True.intro⟩, step136708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108453 : Forces 17 181 16 [1,3,0,0,15,8,14,0,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(371,p 0x2141ac20d59b31492e520e290612828f34618830c2),(370,p 0x1ad69729491084091c318818c2)] ?_
  decide +kernel

theorem step108454 : Forces 17 181 16 [1,3,0,0,0,8,14,15,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d59d314918a40b51c528c4cf34618830c2),(666,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step108455 : Forces 17 181 16 [1,3,0,0,0,8,14,0,10,15,9,12,0,6,5,2] [] Required := by
  refine priced 9999 [(407,p 0x2141ac20d58e6a86b5264b41c520c4cf34618830c2),(162,p 0x10a0d6106ac735464a41c520c44f34618830c2),(81,p 0x8506b06b5654941c4a0c3cd24418820c2),(895,p 0xd6b44a103491c318818c2)] ?_
  decide +kernel

theorem step108456 : Forces 17 181 16 [1,3,0,0,0,8,14,0,10,0,9,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 14 21 ?_
  decide +kernel

theorem step87894 : Forces 17 181 15 [1,3,0,0,0,8,14,0,10,0,9,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step108450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108451⟩, step108452⟩, step108453⟩, True.intro⟩, True.intro⟩, step108454⟩, True.intro⟩, step108455⟩, True.intro⟩, True.intro⟩, step108456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87895 : Forces 17 181 15 [1,3,0,0,0,8,0,14,10,0,9,12,0,6,5,2] [] Required := by
  refine priced 9999 [(620,p 0x42835841ab36629231482e51cc4cf34618830c2),(155,p 0x42835839ab3262922d482649cc3cd2c418820c2),(155,p 0x6b5a294a1e39cc2c91c318818c2),(233,p 0x1ad68a52839ce2c91c318818c2),(310,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step87896 : Forces 17 181 15 [1,3,0,0,0,8,0,0,10,14,9,12,0,6,5,2] [] Required := by
  refine priced 10007 [(278,p 0x42835841ab20d50d6a4cae51cc4cf34618830c2),(278,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(1111,p 0xd6b499e39cc3491c318818c2),(555,p 0x739c2108)] ?_
  decide +kernel

theorem step87897 : Forces 17 181 15 [1,3,0,0,0,8,0,0,10,0,9,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524cae51cc4cf34618830c2),(4,p 0x6cc524bae51cc44f34618830c2),(12,p 0x6cc524baa49cc44f34518828c2),(8,p 0x64b524aa641cc3cb24418820c2),(4,p 0x5ca5248a239cc3491c318818c2),(2,p 0x294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step71365 : Forces 17 181 14 [1,3,0,0,0,8,0,0,10,0,9,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step87890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87891⟩, step87892⟩, step87893⟩, True.intro⟩, step87894⟩, step87895⟩, True.intro⟩, step87896⟩, True.intro⟩, True.intro⟩, step87897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52530 : Forces 17 181 13 [1,3,0,0,0,8,0,0,10,0,9,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71365
  decide +kernel

theorem step52531 : Forces 17 181 13 [1,3,0,0,0,8,0,0,10,0,9,0,12,6,5,2] [] Required := by
  refine priced 9999 [(167,p 0x4283166cc524baa51cc4cf34618830c2),(166,p 0x4283166cc524baa49cc44f2c518828c2),(500,p 0x42731664b524aa649cc3cd24418820c2),(1167,p 0x63185ca52499e39cc34b1c318818c2),(500,p 0x44739c2108)] ?_
  decide +kernel

theorem step11690 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,10,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a32cae59cc4d134618830c2),(741,p 0x10b66316318a2eaa241cc3cd24418820c2),(370,p 0x6d9318b2a89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step11691 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,0,9,10,0,6,5,2] [] Required := by
  refine priced 9998 [(51,p 0x10a0d6106ad0b2cae51cc4d134618830c2),(153,p 0x10a0d6106aceb2cae51cc4cf34618830c2),(102,p 0x10a0d6106acdb2cae51cc4cf34618830c2),(153,p 0x10a0d6106acdb2cae51cc44f34618830c2),(230,p 0x10a0d6106acdb2bae51cc44f34618830c2),(25,p 0x10a0d6106acdb2baa49cc44f34518828c2),(408,p 0xd6b4aa689e39cc2c91c318818c2),(256,p 0x154d11ce71218c6),(51,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step11692 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,0,9,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x85062d0b2cae51cc4cf34618830c2),(51,p 0x85062cdb2bae51cc44f34618830c2),(100,p 0x84f62ccb2bae49cc44f34518828c2),(244,p 0x84e62ccb2baa49cc44f34518828c2),(99,p 0x84e62ccb2baa49cc44f2c518828c2),(300,p 0x74c62ccaeaa641cc3cd24418820c2),(191,p 0x64c62cbaa9a239cc34b24318818c2),(4,p 0x64c62cbaa9a239cc34b1c318818c2),(4,p 0x64c62cbaa8a239cc34b1c318818c2),(144,p 0x64c62cbaa8a239cc3491c318818c2),(78,p 0x318c2a9a239ce2c91c318818c2),(27,p 0x631855344739c59218c6)] ?_
  decide +kernel

theorem step11693 : Forces 17 181 11 [1,3,0,0,0,8,0,0,0,0,0,9,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42db2cae51cc4cf34618830c2),(4,p 0x2141ac42db2bae51cc44f34618830c2),(12,p 0x2141ac3adb2baa49cc44f34518828c2),(8,p 0x2135ac32caeaa641cc3cb24418820c2),(4,p 0x35ad32baa8a239cc3491c318818c2),(2,p 0xd6b4baa9a239ce2c91c318818c2)] ?_
  decide +kernel

theorem step11694 : Forces 17 181 11 [1,3,10,0,0,8,0,0,0,0,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11695 : Forces 17 181 11 [1,3,0,10,0,8,0,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(316,p 0x10a0d6216d965528e622414834618830c2),(316,p 0x10a0d6216d95d528e622394834618830c2),(52,p 0x10a0d61d6595d528e622394834618830c2),(158,p 0x10a0d61965755320e61e314824418820c2),(842,p 0x1755344739c18c6),(369,p 0x5494a439ce)] ?_
  decide +kernel

theorem step11696 : Forces 17 181 11 [1,3,0,0,10,8,0,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(149,p 0x10a0d6216d965728e612728f34618830c2),(597,p 0x10a0d6216d95d528e612728f34618830c2),(150,p 0xd6b4caeaa288e73091c318818c2),(149,p 0xd6b4caaaa278e73091c318818c2),(149,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step11697 : Forces 17 181 11 [1,3,0,0,0,8,10,0,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(81,p 0x10a0d62185b64c41c5a0c5513c718838c2),(243,p 0x10a0d6217595ca41c520c4cf34618830c2),(162,p 0x10a0d61b65754941c4a0c3cd24418820c2),(445,p 0x10a0d61965754941c420c3cd24418820c2),(203,p 0x35ad32aa642103491c318818c2),(1619,p 0x5d54c842059218c6)] ?_
  decide +kernel

theorem step52532 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,0,0,9,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d6216d931282e51cc4cf34618830c2),(4,p 0x10a0d6216d92d282e51cc44f34618830c2),(12,p 0x10a0d61d6d92d282a49cc44f34518828c2),(8,p 0x109ad61965729282641cc3cb24418820c2),(4,p 0x6b5a65729292239cc3491c318818c2),(2,p 0x1ad6975494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step52533 : Forces 17 181 13 [1,3,12,0,0,8,0,10,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step52534 : Forces 17 181 13 [1,3,0,12,0,8,0,10,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(526,p 0x8506b10b6c98941528e622414834618830c2),(527,p 0x84e6b0cb2b94941320e61e314824418820c2),(526,p 0x2ea92948739c18c6)] ?_
  decide +kernel

theorem step52535 : Forces 17 181 13 [1,3,0,0,12,8,0,10,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(263,p 0x8506b10b6c98941728e612729134618830c2),(176,p 0x8506b10b6c98941728e612728f34618830c2),(263,p 0x8506b10b6c96941528e612728f34618830c2),(87,p 0x84d6b0caaa92941120e60e728b1c318818c2),(439,p 0x6b5a5d525290e73891c318818c2)] ?_
  decide +kernel

theorem step52536 : Forces 17 181 13 [1,3,0,0,0,8,12,10,0,0,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(533,p 0x8506b10bac98940b49c524c4d134618830c2),(267,p 0x84f6b0cb2b94940949c4a4c3cd24418820c2),(667,p 0xd6b4baa4a522c91c318818c2),(266,p 0xa5282108)] ?_
  decide +kernel

theorem step52537 : Forces 17 181 13 [1,3,0,0,0,8,0,10,12,0,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(510,p 0x8506b10b6629231482e51cc4cf34618830c2),(63,p 0x8506b10b6629231482a51cc4cf34618830c2),(319,p 0x8506b0cb25a9229482649cc3cd24418820c2),(382,p 0x5ca52839ce2c91c318818c2),(64,p 0x17294a1218c6),(191,p 0xa5282108),(63,p 0x5294)] ?_
  decide +kernel

theorem step87898 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,12,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step87899 : Forces 17 181 15 [1,3,14,0,0,8,0,10,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step87900 : Forces 17 181 15 [1,3,0,14,0,8,0,10,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x42835884e5a8c98941528e622414834618830c2),(667,p 0x42835864c5a8b94941320e61e314824418820c2),(2000,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step87901 : Forces 17 181 15 [1,3,0,0,14,8,0,10,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835884e5a8c98941528e612729134618830c2),(333,p 0xd6b45ad64c94a088e73091c318818c2),(333,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step108457 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,12,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step108458 : Forces 17 181 16 [1,3,15,0,0,8,14,10,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step136709 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,12,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step136710 : Forces 17 181 17 [1,3,16,15,0,8,14,10,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd619316a2a525025271e3148),(1666,p 0x16b5894a4294a)] ?_
  decide +kernel

theorem step136711 : Forces 17 181 17 [1,3,0,15,16,8,14,10,0,12,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step136712 : Forces 17 181 17 [1,3,0,15,0,8,14,10,16,12,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(286,p 0x8506b109cb50c5a462d02d6726414834618830c2),(857,p 0x213dac3262d42d691e314824418820c2),(1428,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step160959 : Forces 17 181 18 [1,3,0,15,0,8,14,10,0,12,16,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step160960 : Forces 17 181 18 [1,3,17,15,0,8,14,10,0,12,16,9,0,6,5,2] [] Required := by
  refine collision 2 4 5 8 32 ?_
  decide +kernel

theorem step160961 : Forces 17 181 18 [1,3,0,15,17,8,14,10,0,12,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step160962 : Forces 17 181 18 [1,3,0,15,0,8,14,10,17,12,16,9,0,6,5,2] [] Required := by
  refine priced 9996 [(615,p 0x8506b0835639aa26414834618830c2),(154,p 0x42835835ab1e314824418820c2)] ?_
  decide +kernel

theorem step160963 : Forces 17 181 18 [1,3,0,15,0,8,14,10,0,12,16,9,17,6,5,2] [] Required := by
  refine collision 9 11 12 15 28 ?_
  decide +kernel

theorem step136713 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,12,16,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step160959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160960⟩, True.intro⟩, step160961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136714 : Forces 17 181 17 [1,3,0,15,0,8,14,10,0,12,0,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step108459 : Forces 17 181 16 [1,3,0,15,0,8,14,10,0,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step136709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136710⟩, True.intro⟩, step136711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136712⟩, True.intro⟩, step136713⟩, True.intro⟩, step136714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108460 : Forces 17 181 16 [1,3,0,0,15,8,14,10,0,12,0,9,0,6,5,2] [] Required := by
  refine priced 9997 [(154,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(461,p 0x2141ac426ad464c4a0524e292612929134618830c2),(154,p 0x10a0d61b316a2e5250252712930d24418820c2),(462,p 0x6b5a2d6b1294891c318818c2),(307,p 0x16b5894a418c6)] ?_
  decide +kernel

theorem step108461 : Forces 17 181 16 [1,3,0,0,0,8,14,10,15,12,0,9,0,6,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(645,p 0x42835864c5a85ad23cd24418820c2),(322,p 0xd6b462d63491c318818c2),(1291,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step108462 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,12,15,9,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step108463 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,12,0,9,15,6,5,2] [] Required := by
  refine collision 6 8 11 13 24 ?_
  decide +kernel

theorem step87902 : Forces 17 181 15 [1,3,0,0,0,8,14,10,0,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108458⟩, step108459⟩, step108460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108461⟩, True.intro⟩, step108462⟩, True.intro⟩, step108463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108464 : Forces 17 181 16 [1,3,0,0,0,8,0,10,14,12,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step108465 : Forces 17 181 16 [1,3,15,0,0,8,0,10,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step108466 : Forces 17 181 16 [1,3,0,15,0,8,0,10,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 80 [(1,p 0x2141ac4272d4316918b41728e626414834618830c2),(2,p 0x2141ac426ad4316918b41528e622394834618830c2),(5,p 0x10a0d619316a16b49320e61e314824418820c2),(14,p 0x2d6b0e738529418c6)] ?_
  decide +kernel

theorem step108467 : Forces 17 181 16 [1,3,0,0,15,8,0,10,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac426ad4316918b41528e612728f34618830c2),(370,p 0x1ad68b5ac78e73091c318818c2)] ?_
  decide +kernel

theorem step108468 : Forces 17 181 16 [1,3,0,0,0,8,15,10,14,12,0,9,0,6,5,2] [] Required := by
  refine priced 10005 [(323,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(645,p 0x42835864c5a85ad23cd24418820c2),(322,p 0xd6b462d63491c318818c2),(1291,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step108469 : Forces 17 181 16 [1,3,0,0,0,8,0,10,14,12,15,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step108470 : Forces 17 181 16 [1,3,0,0,0,8,0,10,14,12,0,9,15,6,5,2] [] Required := by
  refine collision 8 10 12 15 26 ?_
  decide +kernel

theorem step87903 : Forces 17 181 15 [1,3,0,0,0,8,0,10,14,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step108464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108465⟩, step108466⟩, step108467⟩, True.intro⟩, step108468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108469⟩, True.intro⟩, step108470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87904 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,12,14,9,0,6,5,2] [] Required := by
  refine priced 9998 [(143,p 0x42835841ab1cd51931282e51cc4d134618830c2),(571,p 0x42835841ab1cd51931282e51cc44f34618830c2),(429,p 0x94a439ce2c91c318818c2),(143,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step87905 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,12,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71366 : Forces 17 181 14 [1,3,0,0,0,8,0,10,0,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step87898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87899⟩, step87900⟩, step87901⟩, True.intro⟩, step87902⟩, True.intro⟩, step87903⟩, True.intro⟩, step87904⟩, True.intro⟩, step87905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52538 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,12,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71366
  decide +kernel

theorem step52539 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,0,12,9,0,6,5,2] [] Required := by
  refine priced 10001 [(118,p 0x8506b0835675931282e51cc4d134618830c2),(117,p 0x8506b0835675931282e51cc45134618830c2),(118,p 0x8506b0835675931282e51cc44f34618830c2),(353,p 0x8506b083566d931282a51cc44f34618830c2),(235,p 0x6b5a5d325282239cc2c91c318818c2),(235,p 0x6b5a55325282239cc2c91c318818c2),(118,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step52540 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,0,0,9,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x216d931282e51cc4cf34618830c2),(4,p 0x216d92d282e51cc44f34618830c2),(12,p 0x1d6d92d282a49cc44f34518828c2),(8,p 0x1965729282641cc3cb24418820c2),(4,p 0x65729292239cc3491c318818c2),(2,p 0x175494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step28716 : Forces 17 181 12 [1,3,0,0,0,8,0,10,0,0,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step52532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52533⟩, step52534⟩, step52535⟩, True.intro⟩, step52536⟩, True.intro⟩, step52537⟩, step52538⟩, step52539⟩, True.intro⟩, step52540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11698 : Forces 17 181 11 [1,3,0,0,0,8,0,10,0,0,0,9,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28716
  decide +kernel

end Pure17L181
