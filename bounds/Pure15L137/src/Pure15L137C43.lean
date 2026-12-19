import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2016 : Forces 15 137 10 [1,3,0,0,0,0,0,7,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c5245a9055344f34518828c2),(2,p 0x75d5cb52452904d13cd24418820c2),(2,p 0x3abaa529244f3491c318818c2)] ?_
  decide +kernel

theorem step2017 : Forces 15 137 10 [1,3,9,0,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step2018 : Forces 15 137 10 [1,3,0,9,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x3aeba729231482eaa6414834618830c2),(371,p 0x3aeb25a9229482a99e31482c518828c2),(370,p 0x3aeae529229482689a314824418820c2)] ?_
  decide +kernel

theorem step4069 : Forces 15 137 11 [1,3,0,0,9,0,0,7,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step4070 : Forces 15 137 11 [1,3,10,0,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(333,p 0x1d75d314916a4154c831468a41852082902),(334,p 0x1d7592d4916a4154c831468a41852082902),(333,p 0x1d7572d4914a41344731458a41852082902),(333,p 0xeaea94a4913463142108),(1000,p 0x32b94a50f3463142108),(334,p 0x657294a1e318c)] ?_
  decide +kernel

theorem step4071 : Forces 15 137 11 [1,3,0,10,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(188,p 0x1d75d394918a417549314498834618830c2),(437,p 0x1d75d314916a4154c8314398834518828c2),(62,p 0x1d7592d4916a4154c831439882c518828c2),(126,p 0x1d7572d4914a4154c731431882c518828c2),(62,p 0x1d7572d4914a4134c731431882c518828c2),(125,p 0x1d7572d4914a41344731431882c518828c2)] ?_
  decide +kernel

theorem step9076 : Forces 15 137 12 [1,3,0,0,9,10,0,7,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step9077 : Forces 15 137 12 [1,3,11,0,9,10,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x32b94a50739c2108)] ?_
  decide +kernel

theorem step9078 : Forces 15 137 12 [1,3,0,11,9,10,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 9996 [(192,p 0xebae9ca48e520b94730a39449c834618830c2),(625,p 0xebad98a48b520a92730939439c834618830c2),(48,p 0x75754a52439ce24318818c2)] ?_
  decide +kernel

theorem step9079 : Forces 15 137 12 [1,3,0,0,9,10,11,7,5,0,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step9080 : Forces 15 137 12 [1,3,0,0,9,10,0,7,5,11,0,0,6,2] [] Required := by
  refine priced 9996 [(184,p 0xeba72d439691cb41728e614729134618830c2),(184,p 0xeba72d4396918b41528e614729134618830c2),(61,p 0xeba72d4316916b41528e614729134618830c2),(184,p 0xeba72d4316916b41528e612728f34618830c2),(798,p 0x7572d6a10738b1c318818c2)] ?_
  decide +kernel

theorem step9081 : Forces 15 137 12 [1,3,0,0,9,10,0,7,5,0,11,0,6,2] [] Required := by
  refine priced 10004 [(104,p 0xe9cc59d39491aa41728e612729134618830c2),(311,p 0xe9cc59d394918a41524e612728f34618830c2),(259,p 0xe9cc5992d4916a41524e612728d2c518828c2),(362,p 0xe9cc5972d4914a41324e60e728d24418820c2),(518,p 0xc63018c6)] ?_
  decide +kernel

theorem step9082 : Forces 15 137 12 [1,3,0,0,9,10,0,7,5,0,0,11,6,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step4072 : Forces 15 137 11 [1,3,0,0,9,10,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step9076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9077⟩, step9078⟩, True.intro⟩, True.intro⟩, step9079⟩, True.intro⟩, True.intro⟩, step9080⟩, step9081⟩, step9082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4073 : Forces 15 137 11 [1,3,0,0,9,0,10,7,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1d75b314916a40a51c992628f2c518828c2),(455,p 0x75954a52468c628b1c318818c2)] ?_
  decide +kernel

theorem step4074 : Forces 15 137 11 [1,3,0,0,9,0,0,7,5,10,0,0,6,2] [] Required := by
  refine priced 10002 [(164,p 0x1d74e5a872d235682ea94629134618830c2),(164,p 0x1d74e5a872d231682aa92629134618830c2),(218,p 0x1d74e5a862d22d682a990628d2c518828c2),(274,p 0x1d74c5a85ad22d682a990628d2c518828c2),(491,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step4075 : Forces 15 137 11 [1,3,0,0,9,0,0,7,5,0,10,0,6,2] [] Required := by
  refine priced 9999 [(185,p 0x1d398b3a729231482a992628f34618830c2),(463,p 0x1d398b3662922d482a992628d2c518828c2),(185,p 0x1d398b325a922d4826990628d2c518828c2),(278,p 0x1d398b2e5a9229482688e628d24418820c2),(93,p 0x3a6316294a2268c62891c318818c2),(92,p 0xc630318c)] ?_
  decide +kernel

theorem step9083 : Forces 15 137 12 [1,3,0,0,9,0,0,7,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step9084 : Forces 15 137 12 [1,3,11,0,9,0,0,7,5,0,0,10,6,2] [] Required := by
  refine priced 10003 [(189,p 0x75d394918a4174c931468a41852082902),(754,p 0x1d5ca52452904cf18c5162106),(755,p 0x2ea94a4913c63142908),(1887,p 0x2e52943c63182908),(755,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step9085 : Forces 15 137 12 [1,3,0,11,9,0,0,7,5,0,0,10,6,2] [] Required := by
  refine priced 9999 [(333,p 0x75d394918a4154c9314418834618830c2),(667,p 0x7592d4916a4154c831431882c518828c2)] ?_
  decide +kernel

theorem step9086 : Forces 15 137 12 [1,3,0,0,9,11,0,7,5,0,0,10,6,2] [] Required := by
  refine priced 10003 [(417,p 0x75d394918a41528e612729134618830c2),(416,p 0x7572d4914a41324e60e728d24418820c2),(834,p 0x655294910738b1c318818c2)] ?_
  decide +kernel

theorem step9087 : Forces 15 137 12 [1,3,0,0,9,0,11,7,5,0,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step9088 : Forces 15 137 12 [1,3,0,0,9,0,0,7,5,11,0,10,6,2] [] Required := by
  refine collision 8 10 11 13 16 ?_
  decide +kernel

theorem step9089 : Forces 15 137 12 [1,3,0,0,9,0,0,7,5,0,11,10,6,2] [] Required := by
  refine priced 9999 [(351,p 0x3a729231482a992628f34618830c2),(175,p 0x3a62922d482a992628f2c518828c2),(263,p 0x325a922d4826990628d2c518828c2),(264,p 0x1729492678c628b24318818c2),(263,p 0x1529492678c628b1c318818c2)] ?_
  decide +kernel

theorem step4076 : Forces 15 137 11 [1,3,0,0,9,0,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step9083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9084⟩, step9085⟩, True.intro⟩, step9086⟩, step9087⟩, True.intro⟩, True.intro⟩, step9088⟩, step9089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2019 : Forces 15 137 10 [1,3,0,0,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step4069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4070⟩, step4071⟩, True.intro⟩, step4072⟩, step4073⟩, True.intro⟩, True.intro⟩, step4074⟩, step4075⟩, step4076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2020 : Forces 15 137 10 [1,3,0,0,0,9,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10006 [(426,p 0x3aeba729231482a51cc4cf34618830c2),(425,p 0x3aeae5a9229482649cc3cd2c418820c2),(213,p 0x3aeae5a9229482649cc3cd24418820c2),(213,p 0x75754a52441ce3491c318818c2)] ?_
  decide +kernel

theorem step2021 : Forces 15 137 10 [1,3,0,0,0,0,9,7,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x3aeba7292314816a3954cf2c518828c2),(434,p 0x3aeb25a922d4814a39344f2c518828c2),(52,p 0x3aeb25a922d4814a39344d2c518828c2),(139,p 0x3aeae5a92294814a3933cd24418820c2),(18,p 0x1d7572d4914a4113cd24418820c2),(191,p 0x1d7572d4914a4113cb24418820c2),(312,p 0xeb2a94a48f34b24318818c2),(139,p 0xeb2a94a48f34b1c318818c2)] ?_
  decide +kernel

theorem step2022 : Forces 15 137 10 [1,3,0,0,0,0,0,7,5,9,0,0,6,2] [] Required := by
  refine priced 5002 [(230,p 0x3ae9cb50e5a46ad05d54d134618830c2),(115,p 0x3ae98b50b5a45ad055334d2c518828c2),(115,p 0xeae5ad44cf34b24418820c2),(172,p 0x3a5ad644f3491c318818c2)] ?_
  decide +kernel

theorem step2023 : Forces 15 137 10 [1,3,0,0,0,0,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 4999 [(62,p 0x3a731674e52472905d54cf34618830c2),(62,p 0x3a731674c5245a905534cd2c518828c2),(140,p 0x3a731664b5245a904d344d2c518828c2),(202,p 0x3a731664b5245a904d344d2c418820c2),(155,p 0x3a73165cb52452904d134d24418820c2),(31,p 0x74c62c529444d3491c318818c2)] ?_
  decide +kernel

theorem step4077 : Forces 15 137 11 [1,3,0,0,0,0,0,7,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c5245a9055344f34518828c2),(2,p 0x1d5cb52452904d13cd24418820c2),(2,p 0xbaa529244f3491c318818c2)] ?_
  decide +kernel

theorem step4078 : Forces 15 137 11 [1,3,10,0,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step4079 : Forces 15 137 11 [1,3,0,10,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 10001 [(345,p 0xeba729239482eaa6494834618830c2),(689,p 0xeae529229482689a314824418820c2),(173,p 0xcaa529229482679a294824418820c2),(172,p 0xcaa529229482679a294824318818c2)] ?_
  decide +kernel

theorem step9090 : Forces 15 137 12 [1,3,0,0,10,0,0,7,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62922d482a990628f34518828c2),(2,p 0xeae5a9229482688e628d24418820c2),(2,p 0x5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step9091 : Forces 15 137 12 [1,3,11,0,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step28797 : Forces 15 137 14 [1,3,0,11,10,0,0,7,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x75d314916a4154c8314398834518828c2),(2,p 0x7572d4914a413447314318824418820c2),(2,p 0x1754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step28798 : Forces 15 137 14 [1,3,13,11,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step28799 : Forces 15 137 14 [1,3,0,11,10,13,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 9999 [(476,p 0x3ae9ca48c520a94730939441c834618830c2),(318,p 0x1d5ca52452904c839839ca24418820c2),(317,p 0xeae529229482641cc24418820c2),(159,p 0x1754a52441ce1c318818c2)] ?_
  decide +kernel

theorem step28800 : Forces 15 137 14 [1,3,0,11,10,0,13,7,5,0,0,9,6,2] [] Required := by
  refine priced 9999 [(476,p 0x3ae98a48b520528e4c931439882c518828c2),(476,p 0x3ac96a48b520528e4c831431882c518828c2),(477,p 0x65529491e318a1c318818c2)] ?_
  decide +kernel

theorem step28801 : Forces 15 137 14 [1,3,0,11,10,0,0,7,5,13,0,9,6,2] [] Required := by
  refine priced 10004 [(457,p 0x3a72d439691cb41754a314498834618830c2),(91,p 0x3a72d4316916b4154c731431882c518828c2),(365,p 0xb5ac99a318a1c318818c2),(868,p 0x2d6b1e318c1c318818c2)] ?_
  decide +kernel

theorem step28802 : Forces 15 137 14 [1,3,0,11,10,0,0,7,5,0,13,9,6,2] [] Required := by
  refine priced 9996 [(208,p 0x1d39491ca417549314498834618830c2),(1250,p 0x172d4914a413446314318824418820c2),(417,p 0x1e318c)] ?_
  decide +kernel

theorem step17982 : Forces 15 137 13 [1,3,0,11,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28798⟩, True.intro⟩, True.intro⟩, step28799⟩, step28800⟩, True.intro⟩, True.intro⟩, step28801⟩, step28802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9092 : Forces 15 137 12 [1,3,0,11,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step17982
  decide +kernel

theorem step9093 : Forces 15 137 12 [1,3,0,0,10,11,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 10003 [(417,p 0x75d394918a41528e612729134618830c2),(416,p 0x7572d4914a41324e60e728d24418820c2),(834,p 0x655294910738b1c318818c2)] ?_
  decide +kernel

theorem step9094 : Forces 15 137 12 [1,3,0,0,10,0,11,7,5,0,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0x75d314916a40a51c990628f2c518828c2),(1333,p 0x1954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step9095 : Forces 15 137 12 [1,3,0,0,10,0,0,7,5,11,0,9,6,2] [] Required := by
  refine priced 9999 [(238,p 0x74e5a872d239682ea94629334618830c2),(79,p 0x74e5a872d239682ea92629134618830c2),(318,p 0x74e5a862d22d682a990628d2c518828c2),(1111,p 0x2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step9096 : Forces 15 137 12 [1,3,0,0,10,0,0,7,5,0,11,9,6,2] [] Required := by
  refine priced 9999 [(351,p 0x3a729231482a992628f34618830c2),(175,p 0x3a62922d482a992628f2c518828c2),(263,p 0x325a922d4826990628d2c518828c2),(264,p 0x1729492678c628b24318818c2),(263,p 0x1529492678c628b1c318818c2)] ?_
  decide +kernel

theorem step4080 : Forces 15 137 11 [1,3,0,0,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step9090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9091⟩, step9092⟩, True.intro⟩, step9093⟩, step9094⟩, True.intro⟩, True.intro⟩, step9095⟩, step9096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4081 : Forces 15 137 11 [1,3,0,0,0,10,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 9997 [(115,p 0xeba729235482a51cc4d134618830c2),(172,p 0xeba729231482a51cc4d134618830c2),(115,p 0xeba729231482a51cc4cf34618830c2),(403,p 0xeae5a9229482649cc3cd24418820c2),(229,p 0xeae529229482641cc34d24418820c2),(230,p 0x65529492239cc34b1c318818c2),(230,p 0x1754a52439ce3491c318818c2)] ?_
  decide +kernel

theorem step4082 : Forces 15 137 11 [1,3,0,0,0,0,10,7,5,0,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step4083 : Forces 15 137 11 [1,3,0,0,0,0,0,7,5,10,0,9,6,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step4084 : Forces 15 137 11 [1,3,0,0,0,0,0,7,5,0,10,9,6,2] [] Required := by
  refine priced 5001 [(111,p 0x74e5246a9055344d2c518828c2),(667,p 0x5cb52452904d13cd24418820c2)] ?_
  decide +kernel

theorem step2024 : Forces 15 137 10 [1,3,0,0,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step4077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4078⟩, step4079⟩, step4080⟩, step4081⟩, step4082⟩, True.intro⟩, True.intro⟩, step4083⟩, step4084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1337 : Forces 15 137 9 [1,3,0,0,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step2016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2017⟩, step2018⟩, step2019⟩, step2020⟩, step2021⟩, True.intro⟩, True.intro⟩, step2022⟩, step2023⟩, step2024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step806 : Forces 15 137 8 [1,3,0,0,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1337
  decide +kernel

theorem step807 : Forces 15 137 8 [1,3,0,0,0,0,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 9999 [(508,p 0x75d396a1cb4975554cf34618830c2),(95,p 0x75d396a1cb4975554cf2c518828c2),(95,p 0x75d396a1cb4975553cd2c518828c2),(64,p 0x7592d6a16b49554f3cb24418820c2),(222,p 0x3ac96b5154cf34b24418820c2),(159,p 0x1cc6133cd2c91c318818c2)] ?_
  decide +kernel

theorem step808 : Forces 15 137 8 [1,3,0,0,0,0,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x74e62ce9ca4975d34cf34618830c2),(416,p 0x74e62cb96a4954d13cd24418820c2),(417,p 0x74e62cb96a4954d13cb24418820c2),(417,p 0x294a)] ?_
  decide +kernel

theorem step2025 : Forces 15 137 10 [1,3,0,0,0,0,0,0,5,0,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0x3ae98a49755344f34518828c2),(2,p 0x3ab96a4954d13cd24418820c2),(2,p 0x2ea94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step2026 : Forces 15 137 10 [1,3,9,0,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 11 13 13 ?_
  decide +kernel

end Pure15L137
