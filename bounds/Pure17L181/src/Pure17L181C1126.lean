import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90882 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c9683954cf34618830c2),(4,p 0x8506b109ab50c5a4b96839544f34618830c2),(12,p 0x8506b0e9ab50c5a4b94839344f34518828c2),(8,p 0x84d6b0c98b50b5a4a9283913cb24418820c2),(4,p 0x6b5a64b5a8890838f3491c318818c2),(2,p 0x6b5a2d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step90883 : Forces 17 181 15 [1,3,14,0,0,0,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884206962108)] ?_
  decide +kernel

theorem step90884 : Forces 17 181 15 [1,3,0,14,0,0,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(247,p 0x4283586cc5a862d25ca41c9a239482c518828c2),(123,p 0x4283586cc5a862d254a41c89e39482c518828c2),(741,p 0x4283586cc5a862d254a41c89e31482c418820c2),(1482,p 0xb5ac421034529418c6),(493,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step114757 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41ca92628f34618830c2),(4,p 0x42835884d5a862d25cb41ca90628f34618830c2),(12,p 0x42835874d5a862d25ca41c990628f34518828c2),(8,p 0x426b5864c5a85ad254941c88e628b24418820c2),(4,p 0x35ad325ad444841c78c62891c318818c2),(2,p 0xd6b45ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step114758 : Forces 17 181 16 [1,3,15,0,14,0,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b1084063182108)] ?_
  decide +kernel

theorem step114759 : Forces 17 181 16 [1,3,0,15,14,0,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2141ac3662d431692e520e4c831439882c518828c2),(370,p 0x2141ac3662d431692a520e44731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step145637 : Forces 17 181 17 [1,3,0,0,14,15,9,0,12,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145638 : Forces 17 181 17 [1,3,16,0,14,15,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621356a18b497290712830841478a41852082902),(2,p 0x10a0d61d316a18b495290712830841468a41852082902),(5,p 0x16b5884202108)] ?_
  decide +kernel

theorem step145639 : Forces 17 181 17 [1,3,0,16,14,15,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0e98b50c5a4a948389418420a2c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step145640 : Forces 17 181 17 [1,3,0,0,14,15,9,16,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step145641 : Forces 17 181 17 [1,3,0,0,14,15,9,0,12,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step145642 : Forces 17 181 17 [1,3,0,0,14,15,9,0,12,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114760 : Forces 17 181 16 [1,3,0,0,14,15,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145638⟩, step145639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145640⟩, True.intro⟩, True.intro⟩, step145641⟩, True.intro⟩, step145642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114761 : Forces 17 181 16 [1,3,0,0,14,0,9,15,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d61d316a18b48b5a0990628d2c518828c2),(1,p 0x5ad618c61218c6)] ?_
  decide +kernel

theorem step114762 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,10,15,8,0,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0d6106ac6b545ca41c990628f2c518828c2),(385,p 0x21080c63091c318818c2),(1923,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step114763 : Forces 17 181 16 [1,3,0,0,14,0,9,0,12,10,0,8,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41ca92628f34618830c2),(4,p 0x84d5a862d25cb41ca90628f34618830c2),(12,p 0x74d5a862d25ca41c990628f34518828c2),(8,p 0x64c5a85ad254941c88e628b24418820c2),(4,p 0x325ad444841c78c62891c318818c2),(2,p 0x5ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step90885 : Forces 17 181 15 [1,3,0,0,14,0,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114758⟩, step114759⟩, True.intro⟩, step114760⟩, True.intro⟩, step114761⟩, True.intro⟩, True.intro⟩, step114762⟩, True.intro⟩, step114763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114764 : Forces 17 181 16 [1,3,0,0,0,14,9,0,12,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step114765 : Forces 17 181 16 [1,3,15,0,0,14,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step114766 : Forces 17 181 16 [1,3,0,15,0,14,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692a520e21061e31482c418820c2),(2,p 0x2d6b10840529418c6)] ?_
  decide +kernel

theorem step145643 : Forces 17 181 17 [1,3,0,0,15,14,9,0,12,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step145644 : Forces 17 181 17 [1,3,16,0,15,14,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621356a18b497290712830841478a41852082902),(2,p 0x10a0d61d316a18b495290712830841468a41852082902),(5,p 0x16b5884202108)] ?_
  decide +kernel

theorem step145645 : Forces 17 181 17 [1,3,0,16,15,14,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0e98b50c5a4a948389418420a2c518828c2),(1,p 0x16b58842018c6)] ?_
  decide +kernel

theorem step145646 : Forces 17 181 17 [1,3,0,0,15,14,9,16,12,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step145647 : Forces 17 181 17 [1,3,0,0,15,14,9,0,12,10,16,8,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step145648 : Forces 17 181 17 [1,3,0,0,15,14,9,0,12,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114767 : Forces 17 181 16 [1,3,0,0,15,14,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145644⟩, step145645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145646⟩, True.intro⟩, True.intro⟩, step145647⟩, True.intro⟩, step145648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114768 : Forces 17 181 16 [1,3,0,0,0,14,9,15,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 4999 [(294,p 0x4283586cc5a862d23cd24418820c2),(294,p 0x42835864c5a85ad23cd24418820c2),(1471,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step114769 : Forces 17 181 16 [1,3,0,0,0,14,9,0,12,10,15,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step114770 : Forces 17 181 16 [1,3,0,0,0,14,9,0,12,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 23 ?_
  decide +kernel

theorem step90886 : Forces 17 181 15 [1,3,0,0,0,14,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114765⟩, step114766⟩, step114767⟩, True.intro⟩, True.intro⟩, step114768⟩, True.intro⟩, True.intro⟩, step114769⟩, True.intro⟩, step114770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90887 : Forces 17 181 15 [1,3,0,0,0,0,9,14,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(102,p 0x42835884d5a862d2316816b39544f2c518828c2),(714,p 0x2141ac3662d4316916b41344f2c518828c2),(204,p 0x2141ac3662d4316916b41344d2c418820c2),(409,p 0xd6b4c96b50f2c91c318818c2)] ?_
  decide +kernel

theorem step90888 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,10,14,8,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step90889 : Forces 17 181 15 [1,3,0,0,0,0,9,0,12,10,0,8,14,6,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step71739 : Forces 17 181 14 [1,3,0,0,0,0,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90883⟩, step90884⟩, step90885⟩, step90886⟩, True.intro⟩, step90887⟩, True.intro⟩, True.intro⟩, step90888⟩, True.intro⟩, step90889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53807 : Forces 17 181 13 [1,3,0,0,0,0,9,0,12,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71739
  decide +kernel

theorem step53808 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,10,12,8,0,6,5,2] [] Required := by
  refine priced 10002 [(235,p 0x8506b083563daa32c96839544f34618830c2),(236,p 0x8506b0835635aa32b96839544f34618830c2),(235,p 0x8506b0835635aa32b96839344f2c518828c2),(353,p 0xd6b4990840d2c91c318818c2),(1176,p 0x1321081a59218c6)] ?_
  decide +kernel

theorem step53809 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,10,0,8,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a32c9683954cf34618830c2),(4,p 0x21356a32b96839544f34618830c2),(12,p 0x1d356a32b94839344f34518828c2),(8,p 0x19316a2ea9283913cb24418820c2),(4,p 0x192d6a2a890838f3491c318818c2),(2,p 0xb5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step12081 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,10,8,0,6,5,2] [] Required := by
  refine priced 9998 [(138,p 0x10a0d6106ad0b2c9883954d13c718838c2),(83,p 0x10a0d6106aceb2c9883954d13c618830c2),(552,p 0x10a0d6106accb2b94839344f2c518828c2),(37,p 0xbaa890838f2cb1c318818c2),(240,p 0xbaa890838f2c91c318818c2),(37,p 0xba6890838f2c91c318818c2),(276,p 0x2a990840f2c91c318818c2),(37,p 0x2a990840d2c91c318818c2),(221,p 0x5494a42108)] ?_
  decide +kernel

theorem step12082 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,0,8,10,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x42db2c9683954cf34618830c2),(4,p 0x42db2b96839544f34618830c2),(12,p 0x3adb2b94839344f34518828c2),(8,p 0x32caea9283913cb24418820c2),(4,p 0x32baa890838f3491c318818c2),(2,p 0xbaa990840d2c91c318818c2)] ?_
  decide +kernel

theorem step12083 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,0,8,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42db262505d54cf34618830c2),(4,p 0x2141ac42db25a505d544f34618830c2),(12,p 0x2141ac3adb25a5055344f34518828c2),(8,p 0x2135ac32cae52504d13cb24418820c2),(4,p 0xd6b4cae525244f3491c318818c2),(2,p 0xd6b4baa4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step12084 : Forces 17 181 11 [1,3,10,0,0,0,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step12085 : Forces 17 181 11 [1,3,0,10,0,0,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(256,p 0x10a0d62175931282eaa2414834618830c2),(37,p 0x10a0d6216d931282a9a2414834618830c2),(330,p 0x10a0d61d6592d282a9a239482c518828c2),(73,p 0x10a0d61b6572d282689e31482c518828c2),(330,p 0x109cd61965529282689a314824418820c2),(696,p 0x2ea92948f34529418c6),(110,p 0xbaa4a523c631818c6),(73,p 0x2e52943c631818c6)] ?_
  decide +kernel

theorem step12086 : Forces 17 181 11 [1,3,0,0,10,0,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(444,p 0x10a0d62175931282ea92629134618830c2),(223,p 0x10a0d61d6592d282a990628d2c518828c2),(74,p 0x10a0d61b6572d282a990628d2c518828c2),(74,p 0x10a0d619657292826890628d2c518828c2),(148,p 0x1ad6975494a488c63091c318818c2),(148,p 0x1ad6975494a478c63091c318818c2),(148,p 0x175494a478c63091c318818c2)] ?_
  decide +kernel

theorem step53810 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,0,0,8,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d6216d931282e51cc4cf34618830c2),(4,p 0x10a0d6216d92d282e51cc44f34618830c2),(12,p 0x10a0d61d6d92d282a49cc44f34518828c2),(8,p 0x109ad61965729282641cc3cb24418820c2),(4,p 0x6b5a65729292239cc3491c318818c2),(2,p 0x1ad6975494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step53811 : Forces 17 181 13 [1,3,12,0,0,10,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4baa4a521ce7162108)] ?_
  decide +kernel

theorem step53812 : Forces 17 181 13 [1,3,0,12,0,10,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(476,p 0x8506b10b6c98941528e622414834618830c2),(238,p 0x8506b0eb2c96941524e622394834518828c2),(238,p 0x84e6b0cb2a94941320e61a294824418820c2),(159,p 0x175494a439ce1c318818c2),(556,p 0x175494a439ce)] ?_
  decide +kernel

theorem step53813 : Forces 17 181 13 [1,3,0,0,12,10,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(261,p 0x8506b10b6c98941728e612729134618830c2),(131,p 0x8506b10b6c98941728e612728f34618830c2),(262,p 0x8506b10b6c98941528e612728f34618830c2),(130,p 0x8506b0cb2a94941320e610728d24418820c2),(458,p 0x6b5a5d525290e73891c318818c2),(131,p 0xa52839ce)] ?_
  decide +kernel

theorem step53814 : Forces 17 181 13 [1,3,0,0,0,10,12,9,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x8506b10bac98940b49c524c4d134618830c2),(223,p 0x8506b0db2b94940949c4a4c3cd24418820c2),(222,p 0x42835865954a4a04a4e3cd24418820c2),(444,p 0xbaa4a522c91c318818c2),(667,p 0x175494a459218c6)] ?_
  decide +kernel

theorem step53815 : Forces 17 181 13 [1,3,0,0,0,10,0,9,12,0,0,8,0,6,5,2] [] Required := by
  refine priced 10002 [(533,p 0x8506b10b6629231482e51cc4cf34618830c2),(45,p 0x8506b10b6629231482a51cc44f34618830c2),(311,p 0x8506b0cb25a9229482649cc3cd24418820c2),(400,p 0x5ca52839ce2c91c318818c2),(222,p 0xa5282108),(45,p 0x5294)] ?_
  decide +kernel

theorem step90890 : Forces 17 181 15 [1,3,0,0,0,10,0,9,0,12,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90891 : Forces 17 181 15 [1,3,14,0,0,10,0,9,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step90892 : Forces 17 181 15 [1,3,0,14,0,10,0,9,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(196,p 0x42835884e5a8c98941528e622414834618830c2),(196,p 0x42835884d5a8c98941528e622394834618830c2),(588,p 0x42835864c5a8b94941320e61e314824418820c2),(1765,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step90893 : Forces 17 181 15 [1,3,0,0,14,10,0,9,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(543,p 0x42835884e5a8c98941528e612729134618830c2),(109,p 0x42835884e5a8c98941528e612728f34618830c2),(109,p 0x42835864c5a8b94941320e60e728d24418820c2),(326,p 0x5ad625290e73891c318818c2),(543,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step114771 : Forces 17 181 16 [1,3,0,0,0,10,14,9,0,12,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114772 : Forces 17 181 16 [1,3,15,0,0,10,14,9,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step114773 : Forces 17 181 16 [1,3,0,15,0,10,14,9,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x2141ac4272d464c4a0524e292622414834618830c2),(667,p 0x10a0d619316a2e525025271e314824418820c2),(2000,p 0x2d6b12948529418c6)] ?_
  decide +kernel

theorem step114774 : Forces 17 181 16 [1,3,0,0,15,10,14,9,0,12,0,8,0,6,5,2] [] Required := by
  refine priced 10004 [(427,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(122,p 0x2141ac426ad464c4a0524e292612929134618830c2),(305,p 0x8506b0c98b517292812938d24418820c2),(487,p 0x2d6b1294891c318818c2),(122,p 0x94a418c6)] ?_
  decide +kernel

theorem step114775 : Forces 17 181 16 [1,3,0,0,0,10,14,9,15,12,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step114776 : Forces 17 181 16 [1,3,0,0,0,10,14,9,0,12,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114777 : Forces 17 181 16 [1,3,0,0,0,10,14,9,0,12,0,8,15,6,5,2] [] Required := by
  refine collision 6 8 11 13 23 ?_
  decide +kernel

theorem step90894 : Forces 17 181 15 [1,3,0,0,0,10,14,9,0,12,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114772⟩, step114773⟩, step114774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114775⟩, True.intro⟩, step114776⟩, True.intro⟩, step114777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90895 : Forces 17 181 15 [1,3,0,0,0,10,0,9,14,12,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a862d22d682a49cc44d2c518828c2),(1,p 0x16b58739c59218c6)] ?_
  decide +kernel

theorem step90896 : Forces 17 181 15 [1,3,0,0,0,10,0,9,0,12,14,8,0,6,5,2] [] Required := by
  refine priced 10005 [(580,p 0x42835841ab1ed51931282e51cc4d134618830c2),(145,p 0x2141ac1ad59729282641cc3cd24418820c2),(579,p 0x94a439ce2c91c318818c2),(435,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step90897 : Forces 17 181 15 [1,3,0,0,0,10,0,9,0,12,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71740 : Forces 17 181 14 [1,3,0,0,0,10,0,9,0,12,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90891⟩, step90892⟩, step90893⟩, True.intro⟩, step90894⟩, True.intro⟩, step90895⟩, True.intro⟩, step90896⟩, True.intro⟩, step90897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53816 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,12,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71740
  decide +kernel

theorem step53817 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,0,12,8,0,6,5,2] [] Required := by
  refine priced 10002 [(66,p 0x8506b0835675931282e51cc4d134618830c2),(304,p 0x8506b0835675931282e51cc45134618830c2),(67,p 0x8506b083566d931282e51cc44f34618830c2),(251,p 0x8506b083566d931282a49cc44f34618830c2),(13,p 0x8506b0735665729282649cc3cd24418820c2),(556,p 0x6b5a5d325282239cc2c91c318818c2),(53,p 0x12948739c2108)] ?_
  decide +kernel

theorem step53818 : Forces 17 181 13 [1,3,0,0,0,10,0,9,0,0,0,8,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x216d931282e51cc4cf34618830c2),(4,p 0x216d92d282e51cc44f34618830c2),(12,p 0x1d6d92d282a49cc44f34518828c2),(8,p 0x1965729282641cc3cb24418820c2),(4,p 0x65729292239cc3491c318818c2),(2,p 0x175494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step28858 : Forces 17 181 12 [1,3,0,0,0,10,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step53810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53811⟩, step53812⟩, step53813⟩, True.intro⟩, step53814⟩, True.intro⟩, step53815⟩, step53816⟩, step53817⟩, True.intro⟩, step53818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12087 : Forces 17 181 11 [1,3,0,0,0,10,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28858
  decide +kernel

theorem step12088 : Forces 17 181 11 [1,3,0,0,0,0,10,9,0,0,0,8,0,6,5,2] [] Required := by
  refine priced 10001 [(448,p 0x10a0d61f6d92d2814939344f2c518828c2),(45,p 0x10a0d61d657292814939344d2c418820c2),(314,p 0x10a0d61b657292814939144d2c418820c2),(45,p 0x10a0d61b657292814939144d24418820c2),(90,p 0x10a0d619655292812939144d24418820c2),(224,p 0x35ad2ea92948f2c91c318818c2),(1973,p 0x5d525291a59218c6),(45,p 0x5ca528318c)] ?_
  decide +kernel

theorem step12089 : Forces 17 181 11 [1,3,0,0,0,0,0,9,10,0,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x10a0d6216cc52462905d54cf34618830c2),(445,p 0x10a0d61b64c5245a905533cd2c518828c2),(222,p 0x35ad2e529444f2c91c318818c2)] ?_
  decide +kernel

theorem step53819 : Forces 17 181 13 [1,3,0,0,0,0,0,9,0,10,0,8,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a3262505d54cf34618830c2),(4,p 0x10a0d621356a325a505d544f34618830c2),(12,p 0x10a0d61d356a325a5055344f34518828c2),(8,p 0x109ad619316a2e52504d13cb24418820c2),(4,p 0x6b5a64b5a8525244f3491c318818c2),(2,p 0x1ad68b5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step53820 : Forces 17 181 13 [1,3,12,0,0,0,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad625291e6962108)] ?_
  decide +kernel

theorem step53821 : Forces 17 181 13 [1,3,0,12,0,0,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10005 [(323,p 0x8506b109cb51931282eaa2414834618830c2),(322,p 0x8506b0d98b5192d282a89e31482c518828c2),(323,p 0x8506b0c98b51729282689e31482c418820c2),(967,p 0x2d6b12948f34529418c6),(646,p 0x1e318c)] ?_
  decide +kernel

theorem step53822 : Forces 17 181 13 [1,3,0,0,12,0,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x8506b109cb51931282ea92629134618830c2),(371,p 0x8506b0e98b5192d282a990628d2c518828c2),(123,p 0x8506b0d98b517292826890628d2c518828c2),(371,p 0x16b5894a478c63091c318818c2),(246,p 0x1e318c)] ?_
  decide +kernel

theorem step90898 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step90899 : Forces 17 181 15 [1,3,14,0,0,12,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step90900 : Forces 17 181 15 [1,3,0,14,0,12,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9998 [(333,p 0x42835884e5a8c98941528e622414834618830c2),(667,p 0x42835864c5a8b94941320e61e314824418820c2),(2000,p 0x5ad625290e738529418c6)] ?_
  decide +kernel

theorem step114778 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step114779 : Forces 17 181 16 [1,3,15,0,14,12,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step114780 : Forces 17 181 16 [1,3,0,15,14,12,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(25,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(672,p 0x2141ac426ad464c4a0a94730939441c834618830c2),(24,p 0x2141ac426ad464c4a0a92730839441c834618830c2),(75,p 0x10a0d619316a2e52504c839839ca2c518828c2),(224,p 0x16b5894a439ce1c318818c2)] ?_
  decide +kernel

theorem step145649 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145650 : Forces 17 181 17 [1,3,16,0,14,12,15,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step167945 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step167946 : Forces 17 181 18 [1,3,17,16,14,12,15,9,0,10,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 36 ?_
  decide +kernel

theorem step167947 : Forces 17 181 18 [1,3,0,16,14,12,15,9,17,10,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 27 ?_
  decide +kernel

theorem step167948 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,10,17,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 27 ?_
  decide +kernel

theorem step167949 : Forces 17 181 18 [1,3,0,16,14,12,15,9,0,10,0,8,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step145651 : Forces 17 181 17 [1,3,0,16,14,12,15,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167947⟩, True.intro⟩, step167948⟩, True.intro⟩, step167949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145652 : Forces 17 181 17 [1,3,0,0,14,12,15,9,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step145653 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step145654 : Forces 17 181 17 [1,3,0,0,14,12,15,9,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step114781 : Forces 17 181 16 [1,3,0,0,14,12,15,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145650⟩, step145651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145652⟩, True.intro⟩, step145653⟩, True.intro⟩, step145654⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114782 : Forces 17 181 16 [1,3,0,0,14,12,0,9,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 10000 [(62,p 0x2141ac4282d4316918b41728e612728f34618830c2),(308,p 0x2141ac426ad4316918b41728e612728f34618830c2),(556,p 0x2141ac3662d4316916b41524e610728d2c518828c2),(185,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step114783 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,10,15,8,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step114784 : Forces 17 181 16 [1,3,0,0,14,12,0,9,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90901 : Forces 17 181 15 [1,3,0,0,14,12,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114779⟩, step114780⟩, True.intro⟩, True.intro⟩, step114781⟩, True.intro⟩, step114782⟩, True.intro⟩, step114783⟩, True.intro⟩, step114784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114785 : Forces 17 181 16 [1,3,0,0,0,12,14,9,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114786 : Forces 17 181 16 [1,3,15,0,0,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step145655 : Forces 17 181 17 [1,3,0,15,0,12,14,9,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145656 : Forces 17 181 17 [1,3,16,15,0,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step167950 : Forces 17 181 18 [1,3,0,15,16,12,14,9,0,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step167951 : Forces 17 181 18 [1,3,17,15,16,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 35 ?_
  decide +kernel

theorem step167952 : Forces 17 181 18 [1,3,0,15,16,12,14,9,17,10,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 26 ?_
  decide +kernel

theorem step167953 : Forces 17 181 18 [1,3,0,15,16,12,14,9,0,10,17,8,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step167954 : Forces 17 181 18 [1,3,0,15,16,12,14,9,0,10,0,8,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step145657 : Forces 17 181 17 [1,3,0,15,16,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167952⟩, True.intro⟩, step167953⟩, True.intro⟩, step167954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145658 : Forces 17 181 17 [1,3,0,15,0,12,14,9,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step145659 : Forces 17 181 17 [1,3,0,15,0,12,14,9,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step145660 : Forces 17 181 17 [1,3,0,15,0,12,14,9,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step114787 : Forces 17 181 16 [1,3,0,15,0,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145656⟩, True.intro⟩, step145657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145658⟩, True.intro⟩, step145659⟩, True.intro⟩, step145660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145661 : Forces 17 181 17 [1,3,0,0,15,12,14,9,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145662 : Forces 17 181 17 [1,3,16,0,15,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a8b94940949c68841842082102),(2,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step167955 : Forces 17 181 18 [1,3,0,16,15,12,14,9,0,10,0,8,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a34618830c2),(4,p 0x42835884d5a8c96940b49c524c34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c34518828c2),(8,p 0x2135ac3262d45ca4a04a4e24418820c2),(4,p 0x6b5a64b5a852521c318818c2),(2,p 0x1ad68b5ac4a521c318818c2)] ?_
  decide +kernel

theorem step176091 : Forces 17 181 19 [1,3,17,16,15,12,14,9,0,10,0,8,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b109ab519312816938a4984a4a),(4,p 0x42835884d5a8c96940b49c524c),(12,p 0x42835874d5a8c96940a49c4a4c),(8,p 0x2135ac3262d45ca4a04a4e),(4,p 0x6b5a64b5a85252),(2,p 0x1ad68b5ac4a52)] ?_
  decide +kernel

theorem step176092 : Forces 17 181 19 [1,3,17,16,15,12,14,9,18,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 7 10 37 ?_
  decide +kernel

theorem step176093 : Forces 17 181 19 [1,3,17,16,15,12,14,9,0,10,18,8,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step176094 : Forces 17 181 19 [1,3,17,16,15,12,14,9,0,10,0,8,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step167956 : Forces 17 181 18 [1,3,17,16,15,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step176091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176092⟩, True.intro⟩, step176093⟩, True.intro⟩, step176094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167957 : Forces 17 181 18 [1,3,0,16,15,12,14,9,17,10,0,8,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step167958 : Forces 17 181 18 [1,3,0,16,15,12,14,9,0,10,17,8,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 35 ?_
  decide +kernel

theorem step167959 : Forces 17 181 18 [1,3,0,16,15,12,14,9,0,10,0,8,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step145663 : Forces 17 181 17 [1,3,0,16,15,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step167955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167957⟩, True.intro⟩, step167958⟩, True.intro⟩, step167959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145664 : Forces 17 181 17 [1,3,0,0,15,12,14,9,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step145665 : Forces 17 181 17 [1,3,0,0,15,12,14,9,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step145666 : Forces 17 181 17 [1,3,0,0,15,12,14,9,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114788 : Forces 17 181 16 [1,3,0,0,15,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145662⟩, step145663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145664⟩, True.intro⟩, step145665⟩, True.intro⟩, step145666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114789 : Forces 17 181 16 [1,3,0,0,0,12,14,9,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 10001 [(233,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(465,p 0x8506b0e98b50c5a45ad044d2c518828c2),(232,p 0x8506b0d98b50c5a45ad044d2c518828c2),(233,p 0x5ad62c91c318818c2),(232,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step114790 : Forces 17 181 16 [1,3,0,0,0,12,14,9,0,10,15,8,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114791 : Forces 17 181 16 [1,3,0,0,0,12,14,9,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step90902 : Forces 17 181 15 [1,3,0,0,0,12,14,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114786⟩, step114787⟩, step114788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114789⟩, True.intro⟩, step114790⟩, True.intro⟩, step114791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90903 : Forces 17 181 15 [1,3,0,0,0,12,0,9,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 9997 [(245,p 0x42835884e5a862d231682e51cc44f34618830c2),(686,p 0x4283586cc5a862d22d682a49cc44d2c518828c2),(49,p 0x2139ac3262d42d692641cc34b24418820c2),(98,p 0x1ad6992d6a2239cc3491c318818c2),(295,p 0x16b58739c59218c6)] ?_
  decide +kernel

theorem step90904 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,10,14,8,0,6,5,2] [] Required := by
  refine priced 10005 [(580,p 0x42835841ab1ed51931282e51cc4d134618830c2),(145,p 0x2141ac1ad59729282641cc3cd24418820c2),(579,p 0x94a439ce2c91c318818c2),(435,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step90905 : Forces 17 181 15 [1,3,0,0,0,12,0,9,0,10,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71741 : Forces 17 181 14 [1,3,0,0,0,12,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90899⟩, step90900⟩, step90901⟩, True.intro⟩, step90902⟩, True.intro⟩, step90903⟩, True.intro⟩, step90904⟩, True.intro⟩, step90905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53823 : Forces 17 181 13 [1,3,0,0,0,12,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71741
  decide +kernel

theorem step90906 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,10,0,8,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931281693954cf34618830c2),(4,p 0x8506b109ab5192d2816939544f34618830c2),(12,p 0x8506b0e9ab5192d2814939344f34518828c2),(8,p 0x84d6b0c98b51729281293913cb24418820c2),(4,p 0x1ad6992d6a14948f3491c318818c2),(2,p 0x6b5a2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90907 : Forces 17 181 15 [1,3,14,0,0,0,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a46962108)] ?_
  decide +kernel

theorem step90908 : Forces 17 181 15 [1,3,0,14,0,0,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(238,p 0x4283587cd5a8c96940a49c9a239482c518828c2),(714,p 0x42835874c5a8c96940a49c9a239482c518828c2),(477,p 0x5ad625291a294a1c318818c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step90909 : Forces 17 181 15 [1,3,0,0,14,0,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(238,p 0x4283587cd5a8c96940a49c990628f2c518828c2),(714,p 0x42835874c5a8c96940a49c990628f2c518828c2),(477,p 0x5ad625290c63091c318818c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step114792 : Forces 17 181 16 [1,3,0,0,0,14,12,9,0,10,0,8,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step114793 : Forces 17 181 16 [1,3,15,0,0,14,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step145667 : Forces 17 181 17 [1,3,0,15,0,14,12,9,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step145668 : Forces 17 181 17 [1,3,16,15,0,14,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine collision 0 4 5 8 35 ?_
  decide +kernel

theorem step145669 : Forces 17 181 17 [1,3,0,15,16,14,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c96940a49c4a4c2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step145670 : Forces 17 181 17 [1,3,0,15,0,14,12,9,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step145671 : Forces 17 181 17 [1,3,0,15,0,14,12,9,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step145672 : Forces 17 181 17 [1,3,0,15,0,14,12,9,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 5 8 11 15 35 ?_
  decide +kernel

theorem step114794 : Forces 17 181 16 [1,3,0,15,0,14,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145668⟩, True.intro⟩, step145669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145670⟩, True.intro⟩, step145671⟩, True.intro⟩, step145672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step145673 : Forces 17 181 17 [1,3,0,0,15,14,12,9,0,10,0,8,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step145674 : Forces 17 181 17 [1,3,16,0,15,14,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b109ab5192d2814938949878a41852082902),(2,p 0x8506b0e98b519292814938949868a41852082902),(5,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step145675 : Forces 17 181 17 [1,3,0,16,15,14,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a8c96940a49c4a4c2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step145676 : Forces 17 181 17 [1,3,0,0,15,14,12,9,16,10,0,8,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step145677 : Forces 17 181 17 [1,3,0,0,15,14,12,9,0,10,16,8,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 26 ?_
  decide +kernel

theorem step145678 : Forces 17 181 17 [1,3,0,0,15,14,12,9,0,10,0,8,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114795 : Forces 17 181 16 [1,3,0,0,15,14,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step145673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145674⟩, step145675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145676⟩, True.intro⟩, step145677⟩, True.intro⟩, step145678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114796 : Forces 17 181 16 [1,3,0,0,0,14,12,9,15,10,0,8,0,6,5,2] [] Required := by
  refine priced 10001 [(233,p 0x10a0d621396a18b48c5a05ace4d134618830c2),(465,p 0x8506b0e98b50c5a45ad044d2c518828c2),(232,p 0x8506b0d98b50c5a45ad044d2c518828c2),(233,p 0x5ad62c91c318818c2),(232,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step114797 : Forces 17 181 16 [1,3,0,0,0,14,12,9,0,10,15,8,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d5906a8c98940c49c524c4d134618830c2),(1,p 0xd6b44a522c91c318818c2),(2,p 0x4a522c91c318818c2)] ?_
  decide +kernel

theorem step114798 : Forces 17 181 16 [1,3,0,0,0,14,12,9,0,10,0,8,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step90910 : Forces 17 181 15 [1,3,0,0,0,14,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step114792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114793⟩, step114794⟩, step114795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114796⟩, True.intro⟩, step114797⟩, True.intro⟩, step114798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90911 : Forces 17 181 15 [1,3,0,0,0,0,12,9,14,10,0,8,0,6,5,2] [] Required := by
  refine priced 9999 [(102,p 0x42835884d5a862d2316816b39544f2c518828c2),(714,p 0x2141ac3662d4316916b41344f2c518828c2),(204,p 0x2141ac3662d4316916b41344d2c418820c2),(409,p 0xd6b4c96b50f2c91c318818c2)] ?_
  decide +kernel

theorem step90912 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,10,14,8,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step90913 : Forces 17 181 15 [1,3,0,0,0,0,12,9,0,10,0,8,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931281693954cf34618830c2),(4,p 0x109ab5192d2816939544f34618830c2),(12,p 0xe9ab5192d2814939344f34518828c2),(8,p 0xc98b51729281293913cb24418820c2),(4,p 0x192d6a14948f3491c318818c2),(2,p 0x2d6b12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71742 : Forces 17 181 14 [1,3,0,0,0,0,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step90906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90907⟩, step90908⟩, step90909⟩, step90910⟩, True.intro⟩, True.intro⟩, step90911⟩, True.intro⟩, step90912⟩, True.intro⟩, step90913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53824 : Forces 17 181 13 [1,3,0,0,0,0,12,9,0,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71742
  decide +kernel

theorem step53825 : Forces 17 181 13 [1,3,0,0,0,0,0,9,12,10,0,8,0,6,5,2] [] Required := by
  refine priced 10001 [(161,p 0x8506b10a0b50d5a462d06554d134618830c2),(807,p 0x8506b0d98b50c5a45ad05533cd2c518828c2),(161,p 0x5ad63cd2c91c318818c2),(323,p 0xb5ac79a59218c6),(645,p 0x79a294a)] ?_
  decide +kernel

theorem step53826 : Forces 17 181 13 [1,3,0,0,0,0,0,9,0,10,12,8,0,6,5,2] [] Required := by
  refine priced 9999 [(588,p 0x8506b0835641aa36625065545134618830c2),(883,p 0x4a523cd2c91c318818c2),(294,p 0x94a479a59218c6),(588,p 0x1e6962108)] ?_
  decide +kernel

theorem step53827 : Forces 17 181 13 [1,3,0,0,0,0,0,9,0,10,0,8,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x21356a3262505d54cf34618830c2),(4,p 0x21356a325a505d544f34618830c2),(12,p 0x1d356a325a5055344f34518828c2),(8,p 0x19316a2e52504d13cb24418820c2),(4,p 0x64b5a8525244f3491c318818c2),(2,p 0xb5ac4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step28859 : Forces 17 181 12 [1,3,0,0,0,0,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step53819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53820⟩, step53821⟩, step53822⟩, step53823⟩, step53824⟩, True.intro⟩, step53825⟩, True.intro⟩, step53826⟩, True.intro⟩, step53827⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12090 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,10,0,8,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28859
  decide +kernel

theorem step12091 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,10,8,0,6,5,2] [] Required := by
  refine priced 10000 [(65,p 0x10a0d6106aceb262505d54d134618830c2),(64,p 0x10a0d6106aceb262505d545134618830c2),(356,p 0x10a0d6106acdb262505d545134618830c2),(65,p 0x10a0d6106acdb262505d544f34618830c2),(130,p 0x10a0d6106acdb262505d344f2c518828c2),(32,p 0x10a0d6106accb25a5055344f2c518828c2),(32,p 0x84d6b0cae52504d134b24418820c2),(97,p 0xd6b4ba64a5044f2c91c318818c2),(33,p 0xd6b4aa64a5044f2c91c318818c2),(97,p 0x35ad2a4a5244d2c91c318818c2),(259,p 0x35ad2a4a523cd2c91c318818c2),(97,p 0x2a4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step12092 : Forces 17 181 11 [1,3,0,0,0,0,0,9,0,0,0,8,10,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x42db262505d54cf34618830c2),(4,p 0x42db25a505d544f34618830c2),(12,p 0x3adb25a5055344f34518828c2),(8,p 0x32cae52504d13cb24418820c2),(4,p 0xcae525244f3491c318818c2),(2,p 0xbaa4a523cd2c91c318818c2)] ?_
  decide +kernel

theorem step4053 : Forces 17 181 10 [1,3,0,0,0,0,0,9,0,0,0,8,0,6,5,2] [] Required := by
  refine splitGap ?_ step12083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12084⟩, step12085⟩, step12086⟩, step12087⟩, step12088⟩, True.intro⟩, step12089⟩, step12090⟩, step12091⟩, True.intro⟩, step12092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181
