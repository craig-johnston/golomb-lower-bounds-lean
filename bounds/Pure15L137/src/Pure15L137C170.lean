import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2500 : Forces 15 137 10 [1,3,9,8,0,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(98,p 0x3aeba72925d75531ca40e51862883142),(20,p 0x3aeba72925d54d31ca40e51862883142),(98,p 0x3aeba6a925d54d31ca40e51862883142),(19,p 0x3aeba6a925d54d118a40c51862883142),(196,p 0x3aeba5a925d54d118a40c51852882942),(157,p 0x3aeba5a925554d118a40c51852882942),(373,p 0xebab96a4954d13c52902946),(215,p 0x1d65729492689e314a),(275,p 0x1d5d729492689e314a),(39,p 0x6d7294a2279a294a),(118,p 0x657294a2279a294a)] ?_
  decide +kernel

theorem step5730 : Forces 15 137 11 [1,3,0,8,9,0,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c8314398834518828c2),(2,p 0x3aeae5a92553447314318824418820c2),(2,p 0x1d5d529492689e318a1c318818c2)] ?_
  decide +kernel

theorem step5731 : Forces 15 137 11 [1,3,10,8,9,0,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524baa99062873103186),(2,p 0x3aeae5a925534473143188),(2,p 0x1d5d529492689e318a)] ?_
  decide +kernel

theorem step5732 : Forces 15 137 11 [1,3,0,8,9,10,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 10004 [(192,p 0x1d75d31492ea92730939441c834618830c2),(577,p 0x1d75d31492ea92730839439c834518828c2),(193,p 0x1d75b2d492aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step5733 : Forces 15 137 11 [1,3,0,8,9,0,10,0,6,0,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x1d75d31492e520e4c8314398834518828c2),(172,p 0x1d7592d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13151 : Forces 15 137 12 [1,3,0,8,9,0,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c8314398834518828c2),(2,p 0x1d7572d4914a413447314318824418820c2),(2,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step13152 : Forces 15 137 12 [1,3,11,8,9,0,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a99062873103186),(2,p 0x1d7572d4914a4134473143188),(2,p 0x75754a52489e318a)] ?_
  decide +kernel

theorem step13153 : Forces 15 137 12 [1,3,0,8,9,11,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13154 : Forces 15 137 12 [1,3,0,8,9,0,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13155 : Forces 15 137 12 [1,3,0,8,9,0,0,10,6,11,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step13156 : Forces 15 137 12 [1,3,0,8,9,0,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step13157 : Forces 15 137 12 [1,3,0,8,9,0,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5734 : Forces 15 137 11 [1,3,0,8,9,0,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13152⟩, True.intro⟩, True.intro⟩, step13153⟩, step13154⟩, True.intro⟩, True.intro⟩, step13155⟩, step13156⟩, step13157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5735 : Forces 15 137 11 [1,3,0,8,9,0,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 41 [(1,p 0x1d74e5a872d25d5549314418834618830c2),(2,p 0x1d74e5a862d25d54c8314398834518828c2),(1,p 0x1d74b5a85ad255544731431882c518828c2),(1,p 0x318c2239ce)] ?_
  decide +kernel

theorem step5736 : Forces 15 137 11 [1,3,0,8,9,0,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d54c8314398834518828c2),(1,p 0x1d398b2e5a92553447314318824418820c2)] ?_
  decide +kernel

theorem step5737 : Forces 15 137 11 [1,3,0,8,9,0,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step2501 : Forces 15 137 10 [1,3,0,8,9,0,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5731⟩, True.intro⟩, True.intro⟩, step5732⟩, step5733⟩, step5734⟩, True.intro⟩, step5735⟩, step5736⟩, step5737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5738 : Forces 15 137 11 [1,3,0,8,0,9,0,0,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e622394834518828c2),(2,p 0x3aeae5a9255320e61e314824418820c2),(2,p 0xeaea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step5739 : Forces 15 137 11 [1,3,10,8,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3aeae5a9255320e61e3148),(1667,p 0x3abae52924cf1ce61a2948),(833,p 0xb94a5113c7398294a)] ?_
  decide +kernel

theorem step5740 : Forces 15 137 11 [1,3,0,8,10,9,0,0,6,0,0,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1d75d39492ea92730939441c834618830c2),(277,p 0x1d75d31492aa92730939441c834618830c2)] ?_
  decide +kernel

theorem step13158 : Forces 15 137 12 [1,3,0,8,0,9,10,0,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step13159 : Forces 15 137 12 [1,3,11,8,0,9,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step13160 : Forces 15 137 12 [1,3,0,8,11,9,10,0,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step13161 : Forces 15 137 12 [1,3,0,8,0,9,10,11,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step23724 : Forces 15 137 13 [1,3,0,8,0,9,10,0,6,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23725 : Forces 15 137 13 [1,3,12,8,0,9,10,0,6,11,0,0,5,2] [] Required := by
  refine priced 10001 [(381,p 0x75d396a18b49729071483111ca40c51862883142),(857,p 0xeba5ad42d692a4a0e21061e3148),(95,p 0x3ac96b51321071a2948),(96,p 0xeb25ad425081a2948),(95,p 0xe96b589420314a)] ?_
  decide +kernel

theorem step23726 : Forces 15 137 13 [1,3,0,8,12,9,10,0,6,11,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step23727 : Forces 15 137 13 [1,3,0,8,0,9,10,12,6,11,0,0,5,2] [] Required := by
  refine priced 9999 [(164,p 0x3ae9cb50e5a45ad02d672a49483c718838c2),(164,p 0x1d74e5a862d22d6822394834518828c2),(983,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step23728 : Forces 15 137 13 [1,3,0,8,0,9,10,0,6,11,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step23729 : Forces 15 137 13 [1,3,0,8,0,9,10,0,6,11,0,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13162 : Forces 15 137 12 [1,3,0,8,0,9,10,0,6,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step23724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23725⟩, True.intro⟩, step23726⟩, True.intro⟩, True.intro⟩, step23727⟩, True.intro⟩, True.intro⟩, step23728⟩, step23729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13163 : Forces 15 137 12 [1,3,0,8,0,9,10,0,6,0,11,0,5,2] [] Required := by
  refine priced 9996 [(370,p 0xe9cc59d39492e5a0e290626394834618830c2),(741,p 0xe9cc5972d492a4a0e21061e314824418820c2),(185,p 0x74e62cb96a49325071e314824418820c2)] ?_
  decide +kernel

theorem step23730 : Forces 15 137 13 [1,3,0,8,0,9,10,0,6,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23731 : Forces 15 137 13 [1,3,12,8,0,9,10,0,6,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step23732 : Forces 15 137 13 [1,3,0,8,12,9,10,0,6,0,0,11,5,2] [] Required := by
  refine priced 10004 [(185,p 0x3ae9ca4992d071483094144a083c718838c2),(185,p 0x3ae9ca497290714830941442083c718838c2),(186,p 0x3ae9ca4972907148309414420834618830c2),(370,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step23733 : Forces 15 137 13 [1,3,0,8,0,9,10,12,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step23734 : Forces 15 137 13 [1,3,0,8,0,9,10,0,6,12,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step23735 : Forces 15 137 13 [1,3,0,8,0,9,10,0,6,0,12,11,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13164 : Forces 15 137 12 [1,3,0,8,0,9,10,0,6,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step23730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23731⟩, True.intro⟩, step23732⟩, True.intro⟩, True.intro⟩, step23733⟩, True.intro⟩, step23734⟩, step23735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5741 : Forces 15 137 11 [1,3,0,8,0,9,10,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13159⟩, True.intro⟩, step13160⟩, True.intro⟩, True.intro⟩, step13161⟩, True.intro⟩, step13162⟩, step13163⟩, step13164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13165 : Forces 15 137 12 [1,3,0,8,0,9,0,10,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step13166 : Forces 15 137 12 [1,3,11,8,0,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10001 [(435,p 0xebab96a48a520990730f18a40a51852882942),(435,p 0x1d7572d4914a41320e61e3148),(434,p 0x1d6d72d4914a41320e61a3148),(870,p 0x1d5d7294914a4111ce61a2948)] ?_
  decide +kernel

theorem step13167 : Forces 15 137 12 [1,3,0,8,11,9,0,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13168 : Forces 15 137 12 [1,3,0,8,0,9,11,10,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(204,p 0xebae9ca48c5205a8e29462a49483c618830c2),(204,p 0x75d5cb5245290294722314824418820c2),(816,p 0x3aeae5a9229481e314824418820c2),(205,p 0x3adae529229481e314824418820c2)] ?_
  decide +kernel

theorem step13169 : Forces 15 137 12 [1,3,0,8,0,9,0,10,6,11,0,0,5,2] [] Required := by
  refine priced 10003 [(385,p 0xeba72d4396918b41728e626414834618830c2),(128,p 0xeba72d4396918b41528e622394834618830c2),(171,p 0x75d2d6a16b49320e61a314824418820c2),(470,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step13170 : Forces 15 137 12 [1,3,0,8,0,9,0,10,6,0,11,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step13171 : Forces 15 137 12 [1,3,0,8,0,9,0,10,6,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step5742 : Forces 15 137 11 [1,3,0,8,0,9,0,10,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13166⟩, True.intro⟩, step13167⟩, True.intro⟩, step13168⟩, True.intro⟩, True.intro⟩, step13169⟩, step13170⟩, step13171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13172 : Forces 15 137 12 [1,3,0,8,0,9,0,0,6,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step13173 : Forces 15 137 12 [1,3,11,8,0,9,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0xeba72d435692ea94730f1ca40c51862883142),(92,p 0x1d74b5a85ad25511ce61a2948),(833,p 0x1d5cb5a85ad25511ce61a2948),(186,p 0xe96b593447398314a),(92,p 0xe96b5933c7398314a)] ?_
  decide +kernel

theorem step13174 : Forces 15 137 12 [1,3,0,8,11,9,0,0,6,10,0,0,5,2] [] Required := by
  refine priced 99 [(7,p 0xeba72d439692ea94730939441c834618830c2),(1,p 0xeba62d42d692a990730739439c834618830c2),(1,p 0x1d2d6b2639ce1c318818c2)] ?_
  decide +kernel

theorem step23736 : Forces 15 137 13 [1,3,0,8,0,9,11,0,6,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23737 : Forces 15 137 13 [1,3,12,8,0,9,11,0,6,10,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step23738 : Forces 15 137 13 [1,3,0,8,12,9,11,0,6,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step23739 : Forces 15 137 13 [1,3,0,8,0,9,11,12,6,10,0,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0x3ae9cb50e5a462d02d672a49483c718838c2),(1111,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step23740 : Forces 15 137 13 [1,3,0,8,0,9,11,0,6,10,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step32013 : Forces 15 137 14 [1,3,0,8,0,9,11,0,6,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32014 : Forces 15 137 14 [1,3,13,8,0,9,11,0,6,10,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32015 : Forces 15 137 14 [1,3,0,8,13,9,11,0,6,10,0,12,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step32016 : Forces 15 137 14 [1,3,0,8,0,9,11,13,6,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step32017 : Forces 15 137 14 [1,3,0,8,0,9,11,0,6,10,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23741 : Forces 15 137 13 [1,3,0,8,0,9,11,0,6,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step32013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32014⟩, True.intro⟩, step32015⟩, True.intro⟩, True.intro⟩, step32016⟩, True.intro⟩, True.intro⟩, step32017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13175 : Forces 15 137 12 [1,3,0,8,0,9,11,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step23736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23737⟩, True.intro⟩, step23738⟩, True.intro⟩, True.intro⟩, step23739⟩, True.intro⟩, True.intro⟩, step23740⟩, step23741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13176 : Forces 15 137 12 [1,3,0,8,0,9,0,11,6,10,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0xeba72d4396918b41728e626414834618830c2),(1,p 0xeba72d4396918b41528e626414834618830c2),(2,p 0x75b2d6a16b49320e61a314824418820c2),(1,p 0x3ac96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step13177 : Forces 15 137 12 [1,3,0,8,0,9,0,0,6,10,11,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc58e62873125d728e622394834618830c2),(333,p 0x3a731655320e61a314824418820c2)] ?_
  decide +kernel

theorem step13178 : Forces 15 137 12 [1,3,0,8,0,9,0,0,6,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step5743 : Forces 15 137 11 [1,3,0,8,0,9,0,0,6,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step13172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13173⟩, True.intro⟩, step13174⟩, True.intro⟩, step13175⟩, step13176⟩, True.intro⟩, True.intro⟩, step13177⟩, step13178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5744 : Forces 15 137 11 [1,3,0,8,0,9,0,0,6,0,10,0,5,2] [] Required := by
  refine priced 10001 [(68,p 0x1d398b3a72926572ce62641483c618830c2),(69,p 0x1d398b3a729265528e62641483c618830c2),(68,p 0x1d398b3a72925d528e626414834618830c2),(69,p 0x1d398b3a72925d528e622394834618830c2),(137,p 0x1d398b3a72925d524e622394834618830c2),(822,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step13179 : Forces 15 137 12 [1,3,0,8,0,9,0,0,6,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step13180 : Forces 15 137 12 [1,3,11,8,0,9,0,0,6,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step13181 : Forces 15 137 12 [1,3,0,8,11,9,0,0,6,0,0,10,5,2] [] Required := by
  refine priced 10003 [(217,p 0x75d39492ea94730939449c83c618830c2),(435,p 0x75d39492ea92730939439c834618830c2),(218,p 0x7592d492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step23742 : Forces 15 137 13 [1,3,0,8,0,9,11,0,6,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23743 : Forces 15 137 13 [1,3,12,8,0,9,11,0,6,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step23744 : Forces 15 137 13 [1,3,0,8,12,9,11,0,6,0,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step23745 : Forces 15 137 13 [1,3,0,8,0,9,11,12,6,0,0,10,5,2] [] Required := by
  refine priced 9996 [(333,p 0x3ae9ca48b520528e294626414834618830c2),(667,p 0xeae5a9229481e314824418820c2),(333,p 0xeae529229481e314824418820c2)] ?_
  decide +kernel

theorem step32018 : Forces 15 137 14 [1,3,0,8,0,9,11,0,6,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step32019 : Forces 15 137 14 [1,3,13,8,0,9,11,0,6,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step32020 : Forces 15 137 14 [1,3,0,8,13,9,11,0,6,12,0,10,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step37040 : Forces 15 137 15 [1,3,0,8,0,9,11,13,6,12,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step37041 : Forces 15 137 15 [1,3,14,8,0,9,11,13,6,12,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step37042 : Forces 15 137 15 [1,3,0,8,14,9,11,13,6,12,0,10,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step37043 : Forces 15 137 15 [1,3,0,8,0,9,11,13,6,12,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step32021 : Forces 15 137 14 [1,3,0,8,0,9,11,13,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step37040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37041⟩, True.intro⟩, step37042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32022 : Forces 15 137 14 [1,3,0,8,0,9,11,0,6,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step23746 : Forces 15 137 13 [1,3,0,8,0,9,11,0,6,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step32018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32019⟩, True.intro⟩, step32020⟩, True.intro⟩, True.intro⟩, step32021⟩, True.intro⟩, True.intro⟩, step32022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23747 : Forces 15 137 13 [1,3,0,8,0,9,11,0,6,0,12,10,5,2] [] Required := by
  refine priced 10002 [(303,p 0x1d39492e520e250626394834618830c2),(455,p 0x192d492a4a0e25061e394824418820c2),(454,p 0x192d492a4a0e21061e314824418820c2),(152,p 0x172d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step13182 : Forces 15 137 12 [1,3,0,8,0,9,11,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step23742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23743⟩, True.intro⟩, step23744⟩, True.intro⟩, True.intro⟩, step23745⟩, True.intro⟩, step23746⟩, step23747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13183 : Forces 15 137 12 [1,3,0,8,0,9,0,11,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step13184 : Forces 15 137 12 [1,3,0,8,0,9,0,0,6,11,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step13185 : Forces 15 137 12 [1,3,0,8,0,9,0,0,6,0,11,10,5,2] [] Required := by
  refine priced 6 [(1,p 0x325a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step5745 : Forces 15 137 11 [1,3,0,8,0,9,0,0,6,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step13179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13180⟩, True.intro⟩, step13181⟩, True.intro⟩, step13182⟩, step13183⟩, True.intro⟩, step13184⟩, step13185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2502 : Forces 15 137 10 [1,3,0,8,0,9,0,0,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5739⟩, True.intro⟩, step5740⟩, True.intro⟩, step5741⟩, step5742⟩, True.intro⟩, step5743⟩, step5744⟩, step5745⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
