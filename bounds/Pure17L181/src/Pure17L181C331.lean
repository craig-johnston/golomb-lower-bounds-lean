import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19849 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,10,0,8,0,0,5,2] [11] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x218506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x218506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x2184d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x426b5a64b5a88a239cc3491c318818c2),(2,p 0x426b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38803 : Forces 17 181 13 [1,3,11,0,0,6,0,0,9,10,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d265728e62678c41862083102),(4,p 0x10c2835884d5a862d25d728e62278c41862083102),(12,p 0x10c2835874d5a862d25d524e62278c41852082902),(8,p 0x10c26b5864c5a85ad255320e61e58841842082102),(4,p 0x2135ad325ad44511ce61a2108),(2,p 0x2135ad16b5911ce7162108)] ?_
  decide +kernel

theorem step38804 : Forces 17 181 13 [1,3,11,12,0,6,0,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x86141ac3a6ad431692ea9273111ca40c51852882942),(769,p 0x216cd6b0c96b513447398314a)] ?_
  decide +kernel

theorem step38805 : Forces 17 181 13 [1,3,11,0,12,6,0,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(41,p 0x86141ac426ad4356932b94730a39478c41862083102),(187,p 0x86141ac426ad4356932b94730939478c41862083102),(228,p 0x86141ac3e6ad435692ea94730939478c41862083102),(229,p 0x86141ac3e6ad431692ea94730939478c41862083102),(41,p 0x86141ac366ad431692ea94730939478c41862083102),(62,p 0x216cd6b0c96b5114473982108),(104,p 0x84d6b4c96b5114473982108),(62,p 0x2135ad16b5913c73982108),(332,p 0x84d6b45ad644739c2108),(63,p 0x426b5a2d6b2239ce)] ?_
  decide +kernel

theorem step61405 : Forces 17 181 14 [1,3,11,0,0,6,12,0,9,10,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step61406 : Forces 17 181 14 [1,3,11,13,0,6,12,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(111,p 0x430a0d61d356a18b49729071483111ca40c51862883142),(556,p 0x430a0d61d356a18b497290714830f1ca40c51862882942),(111,p 0x430a0d61b356a18b497290714830f1ca40c51862882942),(444,p 0x10b66b5864b5a89908388418314a),(334,p 0x216cd6b0c96b508420294a)] ?_
  decide +kernel

theorem step61407 : Forces 17 181 14 [1,3,11,0,13,6,12,0,9,10,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61408 : Forces 17 181 14 [1,3,11,0,0,6,12,13,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 9997 [(769,p 0x10c2835874d5a862d22d682278c41852082902),(769,p 0x10b66b5864b5a86922106)] ?_
  decide +kernel

theorem step61409 : Forces 17 181 14 [1,3,11,0,0,6,12,0,9,10,13,8,0,0,5,2] [] Required := by
  refine priced 9997 [(381,p 0x430a0d6106ac735435a9325a0e2d062678e41862083102),(190,p 0x218506b0735635aa2e520e29062278c41862083102),(96,p 0x86135ac2a420e21061e58841842082102),(285,p 0x86135ac2a420e21061a58841842082102),(286,p 0x426b5a21081a2108)] ?_
  decide +kernel

theorem step61410 : Forces 17 181 14 [1,3,11,0,0,6,12,0,9,10,0,8,13,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x42839a41cc3a6ad435692e520e29062278c41852082902),(217,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step61411 : Forces 17 181 14 [1,3,11,0,0,6,12,0,9,10,0,8,0,13,5,2] [] Required := by
  refine collision 5 7 13 15 18 ?_
  decide +kernel

theorem step38806 : Forces 17 181 13 [1,3,11,0,0,6,12,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61406⟩, step61407⟩, True.intro⟩, True.intro⟩, step61408⟩, True.intro⟩, True.intro⟩, step61409⟩, True.intro⟩, step61410⟩, step61411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38807 : Forces 17 181 13 [1,3,11,0,0,6,0,12,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x86141ac3a6ad4316918b41528e62268c41862083102),(227,p 0x86141ac366ad4316916b41528e62268c41852082902),(227,p 0x86141ac3662d42d6916b41524e61e68a41842082102),(76,p 0x4309ad619316a16b49320e61e58841842082102),(303,p 0x84d6b4c96b5111ce61a2108)] ?_
  decide +kernel

theorem step38808 : Forces 17 181 13 [1,3,11,0,0,6,0,0,9,10,12,8,0,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x86141ac20d5906a8735265930e62688e41872083902),(436,p 0x86141ac20d58d6a86b5265728e62278e41862083102),(88,p 0x10b66b584d11ce61a48841842082102),(567,p 0x109ad6911ce7162108)] ?_
  decide +kernel

theorem step38809 : Forces 17 181 13 [1,3,11,0,0,6,0,0,9,10,0,8,12,0,5,2] [] Required := by
  refine priced 10003 [(325,p 0x850734839884e5a86ad25d528e62278c41862083102),(415,p 0x85073483986cd5a862d25d528e62268c41852082902),(59,p 0x85073483986cd5a862d255524e62268a41852082902),(89,p 0x85073483986cd5a862d255524e62268a41842082102),(59,p 0x85073483986cd5a862d255524e61e68a41842082102),(59,p 0x107385ad644f1ce61a2108),(355,p 0x39ce)] ?_
  decide +kernel

theorem step38810 : Forces 17 181 13 [1,3,11,0,0,6,0,0,9,10,0,8,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step19850 : Forces 17 181 12 [1,3,11,0,0,6,0,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38804⟩, step38805⟩, True.intro⟩, step38806⟩, step38807⟩, True.intro⟩, True.intro⟩, step38808⟩, True.intro⟩, step38809⟩, step38810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19851 : Forces 17 181 12 [1,3,0,11,0,6,0,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10c2835874d5a862d265528e622394834618830c2),(555,p 0x10c273586cc5a862d255320e61e314824418820c2),(556,p 0xe73839ce)] ?_
  decide +kernel

theorem step19852 : Forces 17 181 12 [1,3,0,0,11,6,0,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 28 [(1,p 0x10c2835884d5a86ad265728e614728f3c618830c2),(1,p 0x10c2835884d5a862d25d528e612728f34618830c2),(1,p 0x109ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step38811 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,10,0,8,0,0,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c2835884d5a862d264b41c520c4cf34618830c2),(4,p 0x10c2835884d5a862d25cb41c520c44f34618830c2),(12,p 0x10c2835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x10c26b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x109ad6992d6a22420e3491c318818c2),(2,p 0x109ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61412 : Forces 17 181 14 [1,3,12,0,0,6,11,0,9,10,0,8,0,0,5,2] [13] Required := by
  refine priced 282 [(4,p 0x86141ac426ad43169325a0e29062678c41862083102),(4,p 0x86141ac426ad431692e5a0e29062278c41862083102),(12,p 0x86141ac3a6ad431692e520e25062278c41852082902),(8,p 0x86135ac3262d42d692a4a0e21061e58841842082102),(4,p 0x84d6b4c96b51121071a2108),(2,p 0x84d6b45ad62108162108)] ?_
  decide +kernel

theorem step61413 : Forces 17 181 14 [1,3,12,13,0,6,11,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10003 [(111,p 0x430a0d61d356a18b49729071483111ca40c51862883142),(556,p 0x430a0d61d356a18b497290714830f1ca40c51862882942),(111,p 0x430a0d61b356a18b497290714830f1ca40c51862882942),(444,p 0x10b66b5864b5a89908388418314a),(334,p 0x216cd6b0c96b508420294a)] ?_
  decide +kernel

theorem step61414 : Forces 17 181 14 [1,3,12,0,13,6,11,0,9,10,0,8,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step61415 : Forces 17 181 14 [1,3,12,0,0,6,11,13,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x218506b109ab50c5a462d02d672678c41862083102),(4,p 0x218506b109ab50c5a45ad02d672278c41862083102),(12,p 0x10c2835874d5a862d22d682278c41852082902),(8,p 0x86135ac3262d42d691e58841842082102),(4,p 0x109ad6992d6a1a2108),(2,p 0x426b5a2d6b162108)] ?_
  decide +kernel

theorem step61416 : Forces 17 181 14 [1,3,12,0,0,6,11,0,9,10,13,8,0,0,5,2] [] Required := by
  refine priced 9997 [(381,p 0x430a0d6106ac735435a9325a0e2d062678e41862083102),(190,p 0x218506b0735635aa2e520e29062278c41862083102),(96,p 0x86135ac2a420e21061e58841842082102),(285,p 0x86135ac2a420e21061a58841842082102),(286,p 0x426b5a21081a2108)] ?_
  decide +kernel

theorem step61417 : Forces 17 181 14 [1,3,12,0,0,6,11,0,9,10,0,8,13,0,5,2] [] Required := by
  refine priced 5002 [(435,p 0x42839a41cc3a6ad435692e520e29062278c41852082902),(217,p 0x107385ad62108162108)] ?_
  decide +kernel

theorem step61418 : Forces 17 181 14 [1,3,12,0,0,6,11,0,9,10,0,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step38812 : Forces 17 181 13 [1,3,12,0,0,6,11,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61413⟩, step61414⟩, True.intro⟩, True.intro⟩, step61415⟩, True.intro⟩, True.intro⟩, step61416⟩, True.intro⟩, step61417⟩, step61418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38813 : Forces 17 181 13 [1,3,0,12,0,6,11,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 9996 [(109,p 0x86141ac4282d4396932620e2d062641483c718838c2),(54,p 0x86141ac4272d43569325a0e2d062641483c718838c2),(382,p 0x86141ac3a6ad431692e520e29061e394834618830c2),(27,p 0x86141ac3662d431692a520e25061e31482c418820c2),(463,p 0x86139ac3262d431692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step38814 : Forces 17 181 13 [1,3,0,0,12,6,11,0,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x86141ac426ad43169325a0e290612828f34618830c2),(1,p 0x86141ac3a6ad431692e520e250610828f34518828c2),(1,p 0x426b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step38815 : Forces 17 181 13 [1,3,0,0,0,6,11,12,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d621356a18b48c5a05ace4cf34618830c2),(4,p 0x430a0d621356a18b48b5a05ace44f34618830c2),(12,p 0x218506b0e9ab50c5a45ad044f34518828c2),(8,p 0x10c26b5864c5a85ad23cb24418820c2),(4,p 0x2135ad325ad43491c318818c2),(2,p 0x84d6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step38816 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,10,12,8,0,0,5,2] [] Required := by
  refine priced 10000 [(339,p 0x86141ac20d58e6a86b5264b41c5a0c4cf3c618830c2),(339,p 0x430a0d6106ac6b5464b41c520c44f34618830c2),(508,p 0x84d6b442102c91c318818c2)] ?_
  decide +kernel

theorem step38817 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,10,0,8,12,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x850734839884d5a862d264b41c520c4cf34618830c2),(5,p 0x850734839874d5a862d25ca41c4a0c44f34518828c2),(2,p 0x85073483986cd5a862d254a41c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step38818 : Forces 17 181 13 [1,3,0,0,0,6,11,0,9,10,0,8,0,12,5,2] [] Required := by
  refine collision 8 10 13 16 19 ?_
  decide +kernel

theorem step19853 : Forces 17 181 12 [1,3,0,0,0,6,11,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step38811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38812⟩, step38813⟩, step38814⟩, True.intro⟩, True.intro⟩, step38815⟩, True.intro⟩, True.intro⟩, step38816⟩, True.intro⟩, step38817⟩, step38818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19854 : Forces 17 181 12 [1,3,0,0,0,6,0,11,9,10,0,8,0,0,5,2] [] Required := by
  refine priced 10004 [(208,p 0x10c2835884d5a862d231682e51cc4cf34618830c2),(313,p 0x10c2835874d5a862d231682a51cc44f34618830c2),(104,p 0x10c283586cc5a862d22d682a51cc44d2c518828c2),(313,p 0x10c283586cc5a862d22d682a49cc3cd2c418820c2),(104,p 0x109ad6992d6a2239cc3491c318818c2),(312,p 0xe73818c6)] ?_
  decide +kernel

theorem step19855 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,10,11,8,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step19856 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,10,0,8,11,0,5,2] [] Required := by
  refine collision 8 10 11 13 19 ?_
  decide +kernel

theorem step38819 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,10,0,8,0,11,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38820 : Forces 17 181 13 [1,3,12,0,0,6,0,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 13 15 16 ?_
  decide +kernel

theorem step38821 : Forces 17 181 13 [1,3,0,12,0,6,0,0,9,10,0,8,0,11,5,2] [] Required := by
  refine priced 1000003 [(7752,p 0x4283588505a872d26592ce62a41483c718838c2),(15504,p 0x4283587cd5a862d265528e622394834618830c2),(23256,p 0x42835874d5a862d25d528e622394834618830c2),(69767,p 0x42735864c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step38822 : Forces 17 181 13 [1,3,0,0,12,6,0,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 13 16 18 ?_
  decide +kernel

theorem step38823 : Forces 17 181 13 [1,3,0,0,0,6,12,0,9,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 13 16 18 ?_
  decide +kernel

theorem step38824 : Forces 17 181 13 [1,3,0,0,0,6,0,12,9,10,0,8,0,11,5,2] [] Required := by
  refine priced 1000003 [(5848,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52632,p 0x42835874d5a862d231682a51cc44f34618830c2),(35087,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(5848,p 0x1ad6992d6a2239cc3491c318818c2),(8772,p 0x1ad6992d6a1e39cc3491c318818c2),(14620,p 0x6b5a2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step38825 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,10,12,8,0,11,5,2] [] Required := by
  refine priced 9999 [(26,p 0x42835841ab20d5106a4cb261cc5513c718838c2),(208,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(235,p 0x2141ac20d58d6a8cae51cc4cf34618830c2),(208,p 0x2141ac20d58d6a8cae51cc44f34618830c2),(599,p 0xd6b489e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step38826 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,10,0,8,12,11,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab50c5a4cae51cc4cf34618830c2),(4,p 0x109ab50c5a4bae51cc44f34618830c2),(12,p 0xe9ab50c5a4baa49cc44f34518828c2),(8,p 0xc98b50b5a4aa641cc3cb24418820c2),(4,p 0x64b5a88a239cc3491c318818c2),(2,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19857 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,10,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step38819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38820⟩, step38821⟩, step38822⟩, True.intro⟩, step38823⟩, step38824⟩, True.intro⟩, True.intro⟩, step38825⟩, True.intro⟩, step38826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8249 : Forces 17 181 11 [1,3,0,0,0,6,0,0,9,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step19849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19850⟩, step19851⟩, step19852⟩, True.intro⟩, step19853⟩, step19854⟩, True.intro⟩, True.intro⟩, step19855⟩, True.intro⟩, step19856⟩, step19857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8250 : Forces 17 181 11 [1,3,0,0,0,6,0,0,9,0,10,8,0,0,5,2] [] Required := by
  refine priced 10004 [(63,p 0x218506b083566cd524cae59cc4cf3c718838c2),(181,p 0x218506b083566cd524cae51cc4cf34618830c2),(108,p 0x218506b083566cc524cae51cc4cf34618830c2),(181,p 0x218506b083566cc524cae51cc44f34618830c2),(190,p 0x218506b083566cc524bae51cc44f34618830c2),(18,p 0x426b5a5ca52499e39cc2c924418820c2),(45,p 0x426b5a5ca52489e39cc2c91c318818c2),(298,p 0x426b5a294a2278e73091c318818c2)] ?_
  decide +kernel

theorem step8251 : Forces 17 181 11 [1,3,0,0,0,6,0,0,9,0,0,8,10,0,5,2] [] Required := by
  refine priced 10000 [(19,p 0x2141cd20e62174d524cae51cc4cf34618830c2),(134,p 0x2141cd20e6216cc524cae51cc4cf34618830c2),(19,p 0x2141cd20e6216cc524baa51cc4cf34518828c2),(612,p 0x2141cd20e61d6cc524baa49cc44f34518828c2),(153,p 0x2141cd20e61b6cc524aaa49cc3cd24418820c2),(38,p 0x2141cd20e61b64b524aa649cc3c924418820c2),(19,p 0x2139cd2ea94a4913c7398294a1c318818c2)] ?_
  decide +kernel

theorem step19858 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,0,8,0,10,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10a0d6216cc524cae51cc4cf34618830c2),(4,p 0x10a0d6216cc524bae51cc44f34618830c2),(12,p 0x10a0d61d6cc524baa49cc44f34518828c2),(8,p 0x109ad61964b524aa641cc3cb24418820c2),(4,p 0x1ad6995ca5248a239cc3491c318818c2),(2,p 0x1ad697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step19859 : Forces 17 181 12 [1,3,11,0,0,6,0,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 15 15 ?_
  decide +kernel

theorem step38827 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,0,8,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b10b6629265728e626394834618830c2),(4,p 0x8506b10b662925d728e622394834618830c2),(12,p 0x8506b0eb662925d524e622394834518828c2),(8,p 0x84d6b0cb25a9255320e61e294824418820c2),(4,p 0x35ad32b94a491447398314a1c318818c2),(2,p 0x35ad2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step38828 : Forces 17 181 13 [1,3,12,11,0,6,0,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step38829 : Forces 17 181 13 [1,3,0,11,12,6,0,0,9,0,0,8,0,10,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x428358861354932b96730a39441c83c718838c2),(14006,p 0x42835885b314932b94730939439c834618830c2),(16807,p 0x42835885b314932a94730839439c834618830c2),(8403,p 0x42835885b31492ea94730839439c834618830c2),(11205,p 0x4283587db31492ea94730839439c834618830c2),(2801,p 0x213dac32c96a4954c939839ca24418820c2),(1400,p 0x2139ac32c96a4954c839839ca24418820c2),(30813,p 0x2135ac32c96a4954c839839ca24418820c2),(4201,p 0xf9ad6195ca5249a241cc24318818c2),(4202,p 0x1ad69754a52489e39cc1c318818c2),(9804,p 0x6b5a5ca52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step61419 : Forces 17 181 14 [1,3,0,11,0,6,12,0,9,0,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835885b3149325a0e290626394834618830c2),(4,p 0x42835885b31492e5a0e290622394834618830c2),(12,p 0x42835875b31492e520e250622394834518828c2),(8,p 0x426b586592d492a4a0e21061e294824418820c2),(4,p 0xd6b4cae529244841c314a1c318818c2),(2,p 0xd6b4b94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step61420 : Forces 17 181 14 [1,3,13,11,0,6,12,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step61421 : Forces 17 181 14 [1,3,0,11,13,6,12,0,9,0,0,8,0,10,5,2] [] Required := by
  refine priced 10001 [(123,p 0x2141ac4309aa499310716830941442083c718838c2),(41,p 0x10a0d62174c524c96838a4184a0a34618830c2),(16,p 0x10a0d62174c524c96838a418420a34618830c2),(106,p 0x10a0d62174c524c94838a418420a34618830c2),(58,p 0x10a0d6216cc524c94838a418420a34618830c2),(90,p 0x10a0d61f6cc524c94838a418420a34618830c2),(16,p 0x10a0d61f6cc524c94838a418420a34518828c2),(344,p 0x10a0d61b64c524a948389418420a2c518828c2),(24,p 0x8506b0db2629254a41c4a0c2c418820c2),(115,p 0x366b58657294926420e24318818c2),(24,p 0x6b5a655294922420e24318818c2),(33,p 0x6b5a655294922420e1c318818c2),(25,p 0x19294a22420e1c318818c2),(90,p 0x5ca52842101c318818c2)] ?_
  decide +kernel

theorem step61422 : Forces 17 181 14 [1,3,0,11,0,6,12,13,9,0,0,8,0,10,5,2] [] Required := by
  refine priced 10003 [(161,p 0x2141ac42d98a48c5205a8e2d462641483c618830c2),(162,p 0x2141ac42d98a48c520528e29462641483c618830c2),(483,p 0x84f6b0cb25a9229481e314824418820c2),(484,p 0x84d6b0cb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step78005 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,13,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step78006 : Forces 17 181 15 [1,3,14,11,0,6,12,0,9,13,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step78007 : Forces 17 181 15 [1,3,0,11,14,6,12,0,9,13,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(370,p 0x10a0d6213d6a1ab4992d0714830a41442083c718838c2),(371,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step78008 : Forces 17 181 15 [1,3,0,11,0,6,12,14,9,13,0,8,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621396a1ab48c5a062ce2d662641483c718838c2),(3,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step78009 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,13,14,8,0,10,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step78010 : Forces 17 181 15 [1,3,0,11,0,6,12,0,9,13,0,8,14,10,5,2] [] Required := by
  refine collision 8 10 11 13 22 ?_
  decide +kernel

theorem step61423 : Forces 17 181 14 [1,3,0,11,0,6,12,0,9,13,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step78005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78006⟩, True.intro⟩, step78007⟩, True.intro⟩, True.intro⟩, step78008⟩, True.intro⟩, True.intro⟩, step78009⟩, True.intro⟩, step78010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61424 : Forces 17 181 14 [1,3,0,11,0,6,12,0,9,0,13,8,0,10,5,2] [] Required := by
  refine priced 9999 [(641,p 0x2141ac20d59b3149325a0e290622394834618830c2),(128,p 0x2141ac20d59b31492e520e290622394834618830c2),(257,p 0xa52842101c318818c2)] ?_
  decide +kernel

theorem step61425 : Forces 17 181 14 [1,3,0,11,0,6,12,0,9,0,0,8,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x85b3149325a0e290626394834618830c2),(4,p 0x85b31492e5a0e290622394834618830c2),(12,p 0x75b31492e520e250622394834518828c2),(8,p 0x6592d492a4a0e21061e294824418820c2),(4,p 0xcae529244841c314a1c318818c2),(2,p 0xb94a508420294a1c318818c2)] ?_
  decide +kernel

theorem step38830 : Forces 17 181 13 [1,3,0,11,0,6,12,0,9,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step61419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61420⟩, True.intro⟩, step61421⟩, True.intro⟩, True.intro⟩, step61422⟩, True.intro⟩, step61423⟩, step61424⟩, True.intro⟩, step61425⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38831 : Forces 17 181 13 [1,3,0,11,0,6,0,12,9,0,0,8,0,10,5,2] [] Required := by
  refine priced 84 [(1,p 0x42835885b314918a41728e626414834618830c2),(2,p 0x42835885b314918a41728e626394834618830c2),(1,p 0x42835885b314918a41528e622394834618830c2),(1,p 0x42835875b314918a41528e622394834618830c2),(3,p 0x4273586592d4914a41320e61a314824418820c2),(1,p 0x1d35ac32b94a49320e61a294824418820c2)] ?_
  decide +kernel

theorem step61426 : Forces 17 181 14 [1,3,0,11,0,6,0,0,9,12,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61427 : Forces 17 181 14 [1,3,13,11,0,6,0,0,9,12,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step61428 : Forces 17 181 14 [1,3,0,11,13,6,0,0,9,12,0,8,0,10,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2141ac4282d4356932b96730a39441c83c718838c2),(14006,p 0x2141ac426ad4316932b94730939439c834618830c2),(16807,p 0x2141ac426ad4316932a94730839439c834618830c2),(8403,p 0x2141ac426ad431692ea94730839439c834618830c2),(11205,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(2801,p 0x109ed619316a16b4954c939839ca24418820c2),(1400,p 0x109cd619316a16b4954c839839ca24418820c2),(30813,p 0x109ad619316a16b4954c839839ca24418820c2),(4201,p 0x3e6b5864b5a89a241cc24318818c2),(14006,p 0x1ad68b5ac89e39cc1c318818c2)] ?_
  decide +kernel

theorem step78011 : Forces 17 181 15 [1,3,0,11,0,6,13,0,9,12,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step78012 : Forces 17 181 15 [1,3,14,11,0,6,13,0,9,12,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step78013 : Forces 17 181 15 [1,3,0,11,14,6,13,0,9,12,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(370,p 0x10a0d6213d6a1ab4992d0714830a41442083c718838c2),(371,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2)] ?_
  decide +kernel

theorem step78014 : Forces 17 181 15 [1,3,0,11,0,6,13,14,9,12,0,8,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621396a1ab48c5a062ce2d662641483c718838c2),(3,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step78015 : Forces 17 181 15 [1,3,0,11,0,6,13,0,9,12,14,8,0,10,5,2] [] Required := by
  refine priced 9999 [(513,p 0x8506b0835635aa325a0e290622394834618830c2),(256,p 0x8506b0835635aa32520e290622394834618830c2),(257,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step78016 : Forces 17 181 15 [1,3,0,11,0,6,13,0,9,12,0,8,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step61429 : Forces 17 181 14 [1,3,0,11,0,6,13,0,9,12,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step78011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78012⟩, True.intro⟩, step78013⟩, True.intro⟩, True.intro⟩, step78014⟩, True.intro⟩, True.intro⟩, step78015⟩, True.intro⟩, step78016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61430 : Forces 17 181 14 [1,3,0,11,0,6,0,13,9,12,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(312,p 0x2141ac426ad4316918b41728e626394834618830c2),(157,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(156,p 0x2141ac3662d4316918b41528e622394834518828c2),(469,p 0x109cd619316a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step61431 : Forces 17 181 14 [1,3,0,11,0,6,0,0,9,12,13,8,0,10,5,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step61432 : Forces 17 181 14 [1,3,0,11,0,6,0,0,9,12,0,8,13,10,5,2] [] Required := by
  refine collision 8 10 11 13 21 ?_
  decide +kernel

theorem step38832 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,12,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step61426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61427⟩, True.intro⟩, step61428⟩, True.intro⟩, step61429⟩, step61430⟩, True.intro⟩, True.intro⟩, step61431⟩, True.intro⟩, step61432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38833 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,12,8,0,10,5,2] [] Required := by
  refine priced 9999 [(641,p 0x42835841ab36629265728e622394834618830c2),(128,p 0x42835841ab3662925d528e622394834618830c2),(257,p 0xa52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step38834 : Forces 17 181 13 [1,3,0,11,0,6,0,0,9,0,0,8,12,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629265728e626394834618830c2),(4,p 0x10b662925d728e622394834618830c2),(12,p 0xeb662925d524e622394834518828c2),(8,p 0xcb25a9255320e61e294824418820c2),(4,p 0x32b94a491447398314a1c318818c2),(2,p 0x2e529444739c294a1c318818c2)] ?_
  decide +kernel

theorem step19860 : Forces 17 181 12 [1,3,0,11,0,6,0,0,9,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step38827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38828⟩, True.intro⟩, step38829⟩, True.intro⟩, step38830⟩, step38831⟩, True.intro⟩, step38832⟩, step38833⟩, True.intro⟩, step38834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19861 : Forces 17 181 12 [1,3,0,0,11,6,0,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 13 16 17 ?_
  decide +kernel

theorem step19862 : Forces 17 181 12 [1,3,0,0,0,6,11,0,9,0,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 13 16 17 ?_
  decide +kernel

theorem step19863 : Forces 17 181 12 [1,3,0,0,0,6,0,11,9,0,0,8,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x8506b10b6629231482e51cc4cf34618830c2),(1,p 0x8506b10b6629231482a51cc44f34618830c2),(1,p 0x84e6b0cb25a9229482649cc3cd24418820c2),(1,p 0x6b5a5d529491e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step38835 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,11,0,8,0,10,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step38836 : Forces 17 181 13 [1,3,12,0,0,6,0,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 15 15 ?_
  decide +kernel

theorem step61433 : Forces 17 181 14 [1,3,0,12,0,6,0,0,9,11,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e626394834618830c2),(4,p 0x42835884d5a862d25d728e622394834618830c2),(12,p 0x42835874d5a862d25d524e622394834518828c2),(8,p 0x426b5864c5a85ad255320e61e294824418820c2),(4,p 0xd6b4c96b511447398314a1c318818c2),(2,p 0xd6b45ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step61434 : Forces 17 181 14 [1,3,13,12,0,6,0,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step61435 : Forces 17 181 14 [1,3,0,12,13,6,0,0,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x2141ac4282d4356932b96730a39441c83c718838c2),(14006,p 0x2141ac426ad4316932b94730939439c834618830c2),(16807,p 0x2141ac426ad4316932a94730839439c834618830c2),(8403,p 0x2141ac426ad431692ea94730839439c834618830c2),(11205,p 0x2141ac3e6ad431692ea94730839439c834618830c2),(2801,p 0x109ed619316a16b4954c939839ca24418820c2),(1400,p 0x109cd619316a16b4954c839839ca24418820c2),(30813,p 0x109ad619316a16b4954c839839ca24418820c2),(4201,p 0x3e6b5864b5a89a241cc24318818c2),(14006,p 0x1ad68b5ac89e39cc1c318818c2)] ?_
  decide +kernel

theorem step78017 : Forces 17 181 15 [1,3,0,12,0,6,13,0,9,11,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step78018 : Forces 17 181 15 [1,3,14,12,0,6,13,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step78019 : Forces 17 181 15 [1,3,0,12,14,6,13,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step78020 : Forces 17 181 15 [1,3,0,12,0,6,13,14,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621396a1ab48c5a062ce2d662641483c718838c2),(3,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step78021 : Forces 17 181 15 [1,3,0,12,0,6,13,0,9,11,14,8,0,10,5,2] [] Required := by
  refine priced 9999 [(513,p 0x8506b0835635aa325a0e290622394834618830c2),(256,p 0x8506b0835635aa32520e290622394834618830c2),(257,p 0x42101c318818c2)] ?_
  decide +kernel

theorem step78022 : Forces 17 181 15 [1,3,0,12,0,6,13,0,9,11,0,8,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step61436 : Forces 17 181 14 [1,3,0,12,0,6,13,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step78017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78018⟩, True.intro⟩, step78019⟩, True.intro⟩, True.intro⟩, step78020⟩, True.intro⟩, True.intro⟩, step78021⟩, True.intro⟩, step78022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61437 : Forces 17 181 14 [1,3,0,12,0,6,0,13,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 10002 [(312,p 0x2141ac426ad4316918b41728e626394834618830c2),(157,p 0x2141ac3a6ad4316918b41728e622394834618830c2),(156,p 0x2141ac3662d4316918b41528e622394834518828c2),(469,p 0x109cd619316a16b49320e61a314824418820c2)] ?_
  decide +kernel

theorem step61438 : Forces 17 181 14 [1,3,0,12,0,6,0,0,9,11,13,8,0,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x10a0d6106ac6b5465528e622394834618830c2),(555,p 0x426b5855320e61e314824418820c2),(556,p 0x39ce)] ?_
  decide +kernel

theorem step61439 : Forces 17 181 14 [1,3,0,12,0,6,0,0,9,11,0,8,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d265728e626394834618830c2),(4,p 0x84d5a862d25d728e622394834618830c2),(12,p 0x74d5a862d25d524e622394834518828c2),(8,p 0x64c5a85ad255320e61e294824418820c2),(4,p 0xc96b511447398314a1c318818c2),(2,p 0x5ad644739c294a1c318818c2)] ?_
  decide +kernel

theorem step38837 : Forces 17 181 13 [1,3,0,12,0,6,0,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step61433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61434⟩, True.intro⟩, step61435⟩, True.intro⟩, step61436⟩, step61437⟩, True.intro⟩, True.intro⟩, step61438⟩, True.intro⟩, step61439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38838 : Forces 17 181 13 [1,3,0,0,12,6,0,0,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x42835884d5a862d265728e612728f34618830c2),(1,p 0x42835874d5a862d25d524e610728f34518828c2),(1,p 0x6b5a2d6b2278e73091c318818c2)] ?_
  decide +kernel

theorem step61440 : Forces 17 181 14 [1,3,0,0,0,6,12,0,9,11,0,8,0,10,5,2] [13] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step61441 : Forces 17 181 14 [1,3,13,0,0,6,12,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 13 16 17 ?_
  decide +kernel

theorem step78023 : Forces 17 181 15 [1,3,0,13,0,6,12,0,9,11,0,8,0,10,5,2] [14] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step78024 : Forces 17 181 15 [1,3,14,13,0,6,12,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 13 16 17 ?_
  decide +kernel

theorem step78025 : Forces 17 181 15 [1,3,0,13,14,6,12,0,9,11,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step78026 : Forces 17 181 15 [1,3,0,13,0,6,12,14,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d621396a1ab48c5a062ce2d662641483c718838c2),(3,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step78027 : Forces 17 181 15 [1,3,0,13,0,6,12,0,9,11,14,8,0,10,5,2] [] Required := by
  refine priced 99 [(2,p 0x10a0d6106ac835441a932620e31062641483c718838c2),(4,p 0x8506b0835635aa325a0e290626394834618830c2),(7,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step78028 : Forces 17 181 15 [1,3,0,13,0,6,12,0,9,11,0,8,14,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step61442 : Forces 17 181 14 [1,3,0,13,0,6,12,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step78023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78024⟩, True.intro⟩, step78025⟩, True.intro⟩, True.intro⟩, step78026⟩, True.intro⟩, True.intro⟩, step78027⟩, True.intro⟩, step78028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61443 : Forces 17 181 14 [1,3,0,0,13,6,12,0,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac426ad43169325a0e290612828f34618830c2),(1,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(1,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step61444 : Forces 17 181 14 [1,3,0,0,0,6,12,13,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 10000 [(339,p 0x10a0d621356a18b48c5a05ace4cf34618830c2),(339,p 0x8506b0e9ab50c5a45ad044f34518828c2),(339,p 0x426b5864c5a85ad23cb24418820c2),(169,p 0xd6b45ad62c91c318818c2)] ?_
  decide +kernel

theorem step61445 : Forces 17 181 14 [1,3,0,0,0,6,12,0,9,11,13,8,0,10,5,2] [] Required := by
  refine priced 99 [(2,p 0x2141ac20d5906a8835264c41c620c4d13c718838c2),(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(7,p 0xd6b442102c91c318818c2),(6,p 0x2108)] ?_
  decide +kernel

theorem step61446 : Forces 17 181 14 [1,3,0,0,0,6,12,0,9,11,0,8,13,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d264b41c520c4cf34618830c2),(4,p 0x84d5a862d25cb41c520c44f34618830c2),(12,p 0x74d5a862d25ca41c4a0c44f34518828c2),(8,p 0x64c5a85ad254941c420c3cb24418820c2),(4,p 0x192d6a22420e3491c318818c2),(2,p 0xb5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step38839 : Forces 17 181 13 [1,3,0,0,0,6,12,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step61440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61441⟩, step61442⟩, step61443⟩, True.intro⟩, True.intro⟩, step61444⟩, True.intro⟩, True.intro⟩, step61445⟩, True.intro⟩, step61446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38840 : Forces 17 181 13 [1,3,0,0,0,6,0,12,9,11,0,8,0,10,5,2] [] Required := by
  refine priced 1000003 [(5848,p 0x42835884d5a862d231682e51cc4cf34618830c2),(52632,p 0x42835874d5a862d231682a51cc44f34618830c2),(35087,p 0x4283586cc5a862d22d682a49cc3cd24418820c2),(5848,p 0x1ad6992d6a2239cc3491c318818c2),(8772,p 0x1ad6992d6a1e39cc3491c318818c2),(14620,p 0x6b5a2d6b1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step38841 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,11,12,8,0,10,5,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step38842 : Forces 17 181 13 [1,3,0,0,0,6,0,0,9,11,0,8,12,10,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step19864 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,11,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step38835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38836⟩, step38837⟩, step38838⟩, True.intro⟩, step38839⟩, step38840⟩, True.intro⟩, True.intro⟩, step38841⟩, True.intro⟩, step38842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19865 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,11,8,0,10,5,2] [] Required := by
  refine priced 10000 [(42,p 0x8506b0835684e524cb261cc4d13c718838c2),(219,p 0x8506b083566cc524cae51cc4cf34618830c2),(431,p 0x8506b083566cc524caa51cc44f34618830c2),(78,p 0x8506b06b5664c524aa649cc3cd24418820c2),(92,p 0x6b5a5ca5248a239cc3491c318818c2),(275,p 0x294a2278e73091c318818c2)] ?_
  decide +kernel

theorem step19866 : Forces 17 181 12 [1,3,0,0,0,6,0,0,9,0,0,8,11,10,5,2] [] Required := by
  refine priced 282 [(4,p 0x216cc524cae51cc4cf34618830c2),(4,p 0x216cc524bae51cc44f34618830c2),(12,p 0x1d6cc524baa49cc44f34518828c2),(8,p 0x1964b524aa641cc3cb24418820c2),(4,p 0x195ca5248a239cc3491c318818c2),(2,p 0x17294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step8252 : Forces 17 181 11 [1,3,0,0,0,6,0,0,9,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step19858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19859⟩, step19860⟩, step19861⟩, True.intro⟩, step19862⟩, step19863⟩, True.intro⟩, step19864⟩, step19865⟩, True.intro⟩, step19866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8253 : Forces 17 181 11 [1,3,0,0,0,6,0,0,0,9,0,8,0,0,5,2] [10] Required := by
  refine priced 282 [(4,p 0x430a0d621356a32cae51cc4cf34618830c2),(4,p 0x430a0d621356a32bae51cc44f34618830c2),(12,p 0x430a0d61d356a32baa49cc44f34518828c2),(8,p 0x4309ad619316a2eaa641cc3cb24418820c2),(4,p 0x109ad6992d6a2a8a239cc3491c318818c2),(2,p 0x109ad68b5ac9a239ce2c91c318818c2)] ?_
  decide +kernel

end Pure17L181
