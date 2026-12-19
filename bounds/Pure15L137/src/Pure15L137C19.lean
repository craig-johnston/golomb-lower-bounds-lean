import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3588 : Forces 15 137 11 [1,3,0,0,7,0,5,0,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c990628f34518828c2),(2,p 0x3a73165d754941c88e628d24418820c2),(2,p 0x73185554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step8278 : Forces 15 137 12 [1,3,10,0,7,0,5,0,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e4c831478c41852082902),(2,p 0x1d398b2ebaa4a0e44731468841842082102),(2,p 0x398c2aaa6420e3c63142108)] ?_
  decide +kernel

theorem step8279 : Forces 15 137 12 [1,3,10,11,7,0,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3a73167595ca41c99062873103186),(2,p 0x1d398b2ebaa4a0e4473143188),(2,p 0x1cc61555321071e318a)] ?_
  decide +kernel

theorem step8280 : Forces 15 137 12 [1,3,10,0,7,11,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 10006 [(538,p 0xe9cc59d7572d0714830a41488e41872083902),(860,p 0x3a631655344841c2108),(107,p 0x318c2a9a2420e)] ?_
  decide +kernel

theorem step8281 : Forces 15 137 12 [1,3,10,0,7,0,5,11,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(182,p 0xe9cc59d5ca4a0524e4c831478a41852082902),(727,p 0xe9cc59d5ca4a0524e4c831468a41852082902),(182,p 0xe9cc5995ca4a0524e4c831468a41852082902),(545,p 0x63185494a4398c)] ?_
  decide +kernel

theorem step17320 : Forces 15 137 13 [1,3,10,0,7,0,5,0,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17321 : Forces 15 137 13 [1,3,10,12,7,0,5,0,11,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step17322 : Forces 15 137 13 [1,3,10,0,7,12,5,0,11,0,9,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x74e62ce9ca4972d0714830941488e41872083902),(238,p 0x3a73165ca524992838841858841842082102),(715,p 0x1d318b2e52924c841c2108)] ?_
  decide +kernel

theorem step17323 : Forces 15 137 13 [1,3,10,0,7,0,5,12,11,0,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x74e62cc96a48a520528e4c831468a41852082902),(1,p 0x18c60a528318c),(1,p 0xc6305294)] ?_
  decide +kernel

theorem step17324 : Forces 15 137 13 [1,3,10,0,7,0,5,0,11,12,9,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17325 : Forces 15 137 13 [1,3,10,0,7,0,5,0,11,0,9,12,6,2] [] Required := by
  refine priced 10002 [(385,p 0x1d31492e520e4c931478a41852082902),(1153,p 0x172d49264a0e3c731458841842082102),(385,p 0x17294926420e3c73142108)] ?_
  decide +kernel

theorem step8282 : Forces 15 137 12 [1,3,10,0,7,0,5,0,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step17320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17321⟩, True.intro⟩, step17322⟩, True.intro⟩, step17323⟩, True.intro⟩, step17324⟩, True.intro⟩, step17325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8283 : Forces 15 137 12 [1,3,10,0,7,0,5,0,0,11,9,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x63184c8420318c)] ?_
  decide +kernel

theorem step8284 : Forces 15 137 12 [1,3,10,0,7,0,5,0,0,0,9,11,6,2] [] Required := by
  refine priced 5 [(1,p 0x32ba64a0e44731458841842082102)] ?_
  decide +kernel

theorem step3589 : Forces 15 137 11 [1,3,10,0,7,0,5,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step8278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8279⟩, True.intro⟩, step8280⟩, True.intro⟩, step8281⟩, step8282⟩, step8283⟩, True.intro⟩, step8284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3590 : Forces 15 137 11 [1,3,0,10,7,0,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acae520e4c8314398834518828c2),(1,p 0x1d398b2ebaa4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step3591 : Forces 15 137 11 [1,3,0,0,7,10,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 9999 [(139,p 0x1d398b3aeb25a0e29061482913c718838c2),(139,p 0x1d398b3aeae5a0e290612828f3c718838c2),(416,p 0x1d398b3abae520e250612828f34518828c2),(417,p 0x74e62cbaa990838b1c318818c2),(139,p 0xd630aa642101c318818c2)] ?_
  decide +kernel

theorem step3592 : Forces 15 137 11 [1,3,0,0,7,0,5,10,0,0,9,0,6,2] [] Required := by
  refine priced 9999 [(800,p 0x1d398b3ab96940a49c992628f2c518828c2),(133,p 0x1d398b3ab94940a49c890628d2c518828c2),(267,p 0x1d398b2ea92940949c78e628b24318818c2)] ?_
  decide +kernel

theorem step8285 : Forces 15 137 12 [1,3,0,0,7,0,5,0,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step17326 : Forces 15 137 13 [1,3,11,0,7,0,5,0,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step17327 : Forces 15 137 13 [1,3,11,12,7,0,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step17328 : Forces 15 137 13 [1,3,11,0,7,12,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x74e62ce9ca4972d0714830941488e41872083902),(238,p 0x3a73165ca524992838841858841842082102),(715,p 0x1d318b2e52924c841c2108)] ?_
  decide +kernel

theorem step17329 : Forces 15 137 13 [1,3,11,0,7,0,5,12,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(714,p 0x74e62ce98a48b520528e4c931478a41852082902),(286,p 0x3a731664b52452904c831468a41852082902),(143,p 0x1d398b2e52923c73142908)] ?_
  decide +kernel

theorem step17330 : Forces 15 137 13 [1,3,11,0,7,0,5,0,10,12,9,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x74e62c731439892e5a0e54931478e41862083102),(682,p 0x74e62c731431892e520e4c831478a41852082902),(227,p 0x18c608420318c),(228,p 0xc630318c)] ?_
  decide +kernel

theorem step17331 : Forces 15 137 13 [1,3,11,0,7,0,5,0,10,0,9,12,6,2] [] Required := by
  refine priced 10002 [(385,p 0x1d31492e520e4c931478a41852082902),(1153,p 0x172d49264a0e3c731458841842082102),(385,p 0x17294926420e3c73142108)] ?_
  decide +kernel

theorem step8286 : Forces 15 137 12 [1,3,11,0,7,0,5,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step17326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17327⟩, True.intro⟩, step17328⟩, True.intro⟩, step17329⟩, True.intro⟩, step17330⟩, True.intro⟩, step17331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8287 : Forces 15 137 12 [1,3,0,11,7,0,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 1667 [(145,p 0xe9cc59d31492e520e4c8314398834518828c2),(24,p 0xe9cc5972949264a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step8288 : Forces 15 137 12 [1,3,0,0,7,11,5,0,10,0,9,0,6,2] [] Required := by
  refine priced 5002 [(149,p 0xe9cc59d39492e5a0e29061282913c718838c2),(119,p 0xe9cc59d39492e5a0e290612828f3c618830c2),(238,p 0x74e62cb94a493250710830b24318818c2),(89,p 0x3a63165ca52489083891c318818c2)] ?_
  decide +kernel

theorem step8289 : Forces 15 137 12 [1,3,0,0,7,0,5,11,10,0,9,0,6,2] [] Required := by
  refine priced 10003 [(712,p 0xe9cc59d314916a40a51c992628f2c518828c2),(135,p 0xe9cc5992d4914a40a51c992628f2c518828c2),(102,p 0x74e62cc96a48a520890628d2c518828c2),(204,p 0x3a73165ca52478e628b24318818c2)] ?_
  decide +kernel

theorem step8290 : Forces 15 137 12 [1,3,0,0,7,0,5,0,10,11,9,0,6,2] [] Required := by
  refine priced 9999 [(417,p 0xe9cc58e62873125cb41ca92628f3c618830c2),(416,p 0xe9cc58e62873125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step8291 : Forces 15 137 12 [1,3,0,0,7,0,5,0,10,0,9,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0x3a62925ca41c990628f34518828c2),(715,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step3593 : Forces 15 137 11 [1,3,0,0,7,0,5,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step8285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8286⟩, step8287⟩, True.intro⟩, step8288⟩, True.intro⟩, step8289⟩, True.intro⟩, step8290⟩, True.intro⟩, step8291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3594 : Forces 15 137 11 [1,3,0,0,7,0,5,0,0,10,9,0,6,2] [] Required := by
  refine priced 10003 [(62,p 0x1d398b1cc51d5cb41ca94628f3c718838c2),(247,p 0x1d398b1cc5195ca41c990628f34518828c2),(617,p 0x1d398b1cc5195ca41c990628f2c518828c2),(123,p 0xe98c59544841c78e62891c318818c2),(124,p 0x63184d121071e318a1c318818c2)] ?_
  decide +kernel

theorem step3595 : Forces 15 137 11 [1,3,0,0,7,0,5,0,0,0,9,10,6,2] [] Required := by
  refine priced 10001 [(286,p 0x7595ca41c992628f34518828c2),(143,p 0x7595ca41c992628f2c518828c2),(285,p 0x7595ca41c990628f2c518828c2),(286,p 0x5d54c941c78e628b2c418820c2),(429,p 0x5d54c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step1870 : Forces 15 137 10 [1,3,0,0,7,0,5,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step3588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3589⟩, step3590⟩, True.intro⟩, step3591⟩, True.intro⟩, step3592⟩, step3593⟩, step3594⟩, True.intro⟩, step3595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1871 : Forces 15 137 10 [1,3,0,0,7,0,5,0,0,0,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1d75954a41c990628f2c518828c2),(834,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step1872 : Forces 15 137 10 [1,3,0,0,0,7,5,0,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c4a0c44f34518828c2),(2,p 0x75d5d754941c420c3cd24418820c2),(2,p 0x3abaaaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step1873 : Forces 15 137 10 [1,3,9,0,0,7,5,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step1874 : Forces 15 137 10 [1,3,0,9,0,7,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(192,p 0x3aebaeae520e29062641483c718838c2),(76,p 0x3aeb2baa520e250622394824418820c2),(153,p 0x3aeb2baa4a0e25061e394824418820c2),(307,p 0x3aeb2baa4a0e21061e394824418820c2),(498,p 0x3aeaebaa4a0e21061e314824418820c2),(153,p 0x3aeaeaaa4a0e21061e314824418820c2),(39,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step1875 : Forces 15 137 10 [1,3,0,0,9,7,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(513,p 0x3aebaeae5a0e29061282913c718838c2),(513,p 0x1d757553210710830b1c318818c2),(256,p 0xeaeaaa99083891c318818c2)] ?_
  decide +kernel

theorem step1876 : Forces 15 137 10 [1,3,0,0,0,7,5,9,0,0,0,0,6,2] [] Required := by
  refine priced 9999 [(714,p 0x3aebab96940a49c4a4c44f2c518828c2),(357,p 0x3aeb2b94940a49c4a4c44d2c418820c2),(358,p 0xeaeaa64a502c91c318818c2)] ?_
  decide +kernel

theorem step3596 : Forces 15 137 11 [1,3,0,0,0,7,5,0,9,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step3597 : Forces 15 137 11 [1,3,10,0,0,7,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xcae52942108162108)] ?_
  decide +kernel

theorem step3598 : Forces 15 137 11 [1,3,0,10,0,7,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x1d75d39492e5a0e29062641483c718838c2),(139,p 0x1d7592d492a520e25061e394824418820c2),(833,p 0x1d7572d492a4a0e21061e314824418820c2),(694,p 0xc6305294)] ?_
  decide +kernel

theorem step3599 : Forces 15 137 11 [1,3,0,0,10,7,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 9999 [(476,p 0x1d75d39492e5a0e29061482913c718838c2),(238,p 0x75b5ca524990838b1c318818c2),(476,p 0x7595ca524990838b1c318818c2),(239,p 0x1d64a528990838b1c318818c2)] ?_
  decide +kernel

theorem step3600 : Forces 15 137 11 [1,3,0,0,0,7,5,10,9,0,0,0,6,2] [] Required := by
  refine priced 10000 [(208,p 0x1d75d394918a40b51c528c4cf2c518828c2),(417,p 0xebac96a48a520528e4cf2c518828c2),(208,p 0xebab96a48a520528e3cd24418820c2),(209,p 0x75d5cb52452903cd24418820c2),(208,p 0x75d5cb524529034b24418820c2),(208,p 0x3abaa52922c91c318818c2)] ?_
  decide +kernel

theorem step8292 : Forces 15 137 12 [1,3,0,0,0,7,5,0,9,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step8293 : Forces 15 137 12 [1,3,11,0,0,7,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 9999 [(294,p 0xeba72d439692e5a0e29062678e41872083902),(98,p 0xeba72d439692e5a0e29062678e41862083102),(588,p 0xeba62d42d692a4a0e25061e68841842082102),(196,p 0xe96b59321071a2108),(197,p 0x3a5ad62108162108)] ?_
  decide +kernel

theorem step8294 : Forces 15 137 12 [1,3,0,11,0,7,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 10007 [(313,p 0xeba72d439692e5a0e29062641483c718838c2),(468,p 0xeba6ad42d692a520e25061e394824418820c2),(313,p 0xeba5ad42d692a4a0e21061e314824418820c2),(625,p 0xc63018c6)] ?_
  decide +kernel

theorem step8295 : Forces 15 137 12 [1,3,0,0,11,7,5,0,9,10,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8296 : Forces 15 137 12 [1,3,0,0,0,7,5,11,9,10,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step8297 : Forces 15 137 12 [1,3,0,0,0,7,5,0,9,10,11,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0xe9cc58e628731264b41c5a0c5513c718838c2),(741,p 0x74e62c63144c941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step8298 : Forces 15 137 12 [1,3,0,0,0,7,5,0,9,10,0,11,6,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step3601 : Forces 15 137 11 [1,3,0,0,0,7,5,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step8292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8293⟩, step8294⟩, step8295⟩, True.intro⟩, True.intro⟩, step8296⟩, True.intro⟩, True.intro⟩, step8297⟩, step8298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3602 : Forces 15 137 11 [1,3,0,0,0,7,5,0,9,0,10,0,6,2] [] Required := by
  refine priced 10003 [(184,p 0x1d398b3a72925cb41c520c4d13c718838c2),(102,p 0x1d398b3a72925cb41c520c4cf3c618830c2),(205,p 0x1d398b3a72925cb41c520c4cf34518828c2),(61,p 0x1d398b2e5a924c941c4a0c3cb24418820c2),(552,p 0x1d398b2e5a924c941c420c3cb24418820c2),(62,p 0x1d398b2e52924c941c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step8299 : Forces 15 137 12 [1,3,0,0,0,7,5,0,9,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step8300 : Forces 15 137 12 [1,3,11,0,0,7,5,0,9,0,0,10,6,2] [] Required := by
  refine priced 10003 [(225,p 0x75d39492e5a0e29062678e41872083902),(1011,p 0x7572d492a4a0e21061e68841842082102),(337,p 0x2ea94a49321071a2108),(449,p 0x5ca528294a)] ?_
  decide +kernel

theorem step8301 : Forces 15 137 12 [1,3,0,11,0,7,5,0,9,0,0,10,6,2] [] Required := by
  refine priced 10005 [(265,p 0x75d39492e5a0e29062641483c718838c2),(52,p 0x75b2d492a520e250622394824418820c2),(53,p 0x75b2d492a4a0e25061e394824418820c2),(53,p 0x7592d492a4a0e25061e394824418820c2),(847,p 0x7572d492a4a0e21061e314824418820c2),(688,p 0x5294)] ?_
  decide +kernel

theorem step8302 : Forces 15 137 12 [1,3,0,0,11,7,5,0,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step8303 : Forces 15 137 12 [1,3,0,0,0,7,5,11,9,0,0,10,6,2] [] Required := by
  refine collision 6 8 11 13 16 ?_
  decide +kernel

theorem step28660 : Forces 15 137 14 [1,3,0,0,0,7,5,0,9,11,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step28661 : Forces 15 137 14 [1,3,13,0,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28662 : Forces 15 137 14 [1,3,0,13,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine priced 10004 [(323,p 0x3a72d439692e5a0e29062641483c718838c2),(752,p 0x3a62d42d692a4a0e25061e314824418820c2),(215,p 0x16b588420314a1c318818c2)] ?_
  decide +kernel

theorem step28663 : Forces 15 137 14 [1,3,0,0,13,7,5,0,9,11,0,10,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step28664 : Forces 15 137 14 [1,3,0,0,0,7,5,13,9,11,0,10,6,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step28665 : Forces 15 137 14 [1,3,0,0,0,7,5,0,9,11,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step17332 : Forces 15 137 13 [1,3,0,0,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step28660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28661⟩, step28662⟩, step28663⟩, True.intro⟩, True.intro⟩, step28664⟩, True.intro⟩, True.intro⟩, step28665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8304 : Forces 15 137 12 [1,3,0,0,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step17332
  decide +kernel

theorem step8305 : Forces 15 137 12 [1,3,0,0,0,7,5,0,9,0,11,10,6,2] [] Required := by
  refine priced 9999 [(488,p 0x3a629254941c4a0c44f2c418820c2),(975,p 0x325a924c941c4a0c3cd24418820c2),(244,p 0x5ca52442103491c318818c2),(732,p 0x294a)] ?_
  decide +kernel

theorem step3603 : Forces 15 137 11 [1,3,0,0,0,7,5,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step8299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8300⟩, step8301⟩, step8302⟩, True.intro⟩, True.intro⟩, step8303⟩, True.intro⟩, step8304⟩, step8305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1877 : Forces 15 137 10 [1,3,0,0,0,7,5,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step3596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3597⟩, step3598⟩, step3599⟩, True.intro⟩, True.intro⟩, step3600⟩, True.intro⟩, step3601⟩, step3602⟩, step3603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3604 : Forces 15 137 11 [1,3,0,0,0,7,5,0,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step3605 : Forces 15 137 11 [1,3,10,0,0,7,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 10008 [(313,p 0x1d74e5a8eae5a0e29062678e41872083902),(625,p 0x1d64b5a8aa6420e21061e58841842082102),(312,p 0x3ab96b51544841c6922106),(1250,p 0xc96b5932108162108),(313,p 0x325ad64c8420294a),(1250,p 0x192d6b264210)] ?_
  decide +kernel

theorem step3606 : Forces 15 137 11 [1,3,0,10,0,7,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(155,p 0x1d74e5a8eae5a0e29062641483c718838c2),(116,p 0x1d74e5a8caa520e290622394834518828c2),(737,p 0x1d74c5a8baa4a0e25061e394824418820c2),(116,p 0x1d74c5a8ba64a0e21061e314824418820c2),(233,p 0x1d64b5a8aa6420e21061e294824418820c2),(77,p 0xc6304a52)] ?_
  decide +kernel

theorem step3607 : Forces 15 137 11 [1,3,0,0,10,7,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(236,p 0x1d74e5a8eae5a0e29061482913c718838c2),(141,p 0x1d74e5a8eae520e250612828f34618830c2),(95,p 0x1d74e5a8cae520e250610828f34518828c2),(188,p 0x1d74e5a8baa520e250610828f2c518828c2),(519,p 0xeb25ad4553210710830b1c318818c2),(189,p 0x1d64b5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step3608 : Forces 15 137 11 [1,3,0,0,0,7,5,10,0,9,0,0,6,2] [] Required := by
  refine priced 10001 [(581,p 0x1d74e5a8b96940a49c524c44f34518828c2),(117,p 0x1d74e5a8b94940a49c524c44f2c418820c2),(116,p 0x1d74e5a8b94940a49c4a4c44d2c418820c2),(233,p 0xeba62d454a4a04a4e3cd24418820c2),(116,p 0x7572d6a2a4a5034924318818c2),(232,p 0x7572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step8306 : Forces 15 137 12 [1,3,0,0,0,7,5,0,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step8307 : Forces 15 137 12 [1,3,11,0,0,7,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 10004 [(435,p 0xeba72d439692e5a0e29062678e41872083902),(145,p 0xeba62d42d692a520e25061e58841842082102),(290,p 0xeba62d42d69264a0e21061e58841842082102),(869,p 0xd96b5912107162108)] ?_
  decide +kernel

theorem step8308 : Forces 15 137 12 [1,3,0,11,0,7,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 10007 [(313,p 0xeba72d439692e5a0e29062641483c718838c2),(468,p 0xeba6ad42d692a520e25061e394824418820c2),(313,p 0xeba5ad42d692a4a0e21061e314824418820c2),(625,p 0xc63018c6)] ?_
  decide +kernel

theorem step8309 : Forces 15 137 12 [1,3,0,0,11,7,5,0,10,9,0,0,6,2] [] Required := by
  refine priced 5002 [(345,p 0xeba72d439692e5a0e290612828f3c618830c2),(172,p 0x74b5ac99083891c318818c2)] ?_
  decide +kernel

theorem step8310 : Forces 15 137 12 [1,3,0,0,0,7,5,11,10,9,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step8311 : Forces 15 137 12 [1,3,0,0,0,7,5,0,10,9,11,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0xe9cc58e628731264b41c5a0c5513c718838c2),(741,p 0x74e62c63144c941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step8312 : Forces 15 137 12 [1,3,0,0,0,7,5,0,10,9,0,11,6,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step3609 : Forces 15 137 11 [1,3,0,0,0,7,5,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step8306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8307⟩, step8308⟩, step8309⟩, True.intro⟩, True.intro⟩, step8310⟩, True.intro⟩, True.intro⟩, step8311⟩, step8312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3610 : Forces 15 137 11 [1,3,0,0,0,7,5,0,0,9,10,0,6,2] [] Required := by
  refine priced 10003 [(374,p 0x1d398b1cc51d5cb41c5a0c4d13c718838c2),(104,p 0x1d398b1cc51754941c420c44d24418820c2),(105,p 0x1d398b1ac51754941c420c3cd24418820c2),(344,p 0x1d398b18c51754941c420c3cb24418820c2),(104,p 0x1d398b18c5174c941c420c3cb24418820c2),(30,p 0xe98c59544841c420c3c91c318818c2),(120,p 0xe98c59344841c420c3491c318818c2)] ?_
  decide +kernel

theorem step3611 : Forces 15 137 11 [1,3,0,0,0,7,5,0,0,9,0,10,6,2] [] Required := by
  refine priced 9999 [(476,p 0xe9cb51954a41c520c44f2c518828c2),(476,p 0xe9cb51954a41c4a0c44f2c518828c2),(477,p 0xb5acaa2420e2c91c318818c2)] ?_
  decide +kernel

theorem step1878 : Forces 15 137 10 [1,3,0,0,0,7,5,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step3604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3605⟩, step3606⟩, step3607⟩, True.intro⟩, True.intro⟩, step3608⟩, step3609⟩, True.intro⟩, step3610⟩, step3611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1879 : Forces 15 137 10 [1,3,0,0,0,7,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 10007 [(320,p 0x3a731675d64b41c5a0c4d13c718838c2),(36,p 0x3a731675d5cb41c520c4d13c718838c2),(62,p 0x3a731675754941c4a0c44d24418820c2),(178,p 0x3a73166574c941c4a0c44d24418820c2),(480,p 0x3a73166574c941c420c3cb24418820c2),(8,p 0x3a63165d544841c420c3c91c318818c2),(107,p 0x358c2e9a2420e3491c318818c2)] ?_
  decide +kernel

theorem step1880 : Forces 15 137 10 [1,3,0,0,0,7,5,0,0,0,0,9,6,2] [] Required := by
  refine priced 10002 [(556,p 0x1d75954a41c4a0c44f2c518828c2),(555,p 0x1d65754941c4a0c3cf24418820c2),(556,p 0xbaaaa2420e3491c318818c2)] ?_
  decide +kernel

theorem step1244 : Forces 15 137 9 [1,3,0,0,0,7,5,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step1872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1873⟩, step1874⟩, step1875⟩, True.intro⟩, True.intro⟩, step1876⟩, step1877⟩, step1878⟩, step1879⟩, step1880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step724 : Forces 15 137 8 [1,3,0,0,0,7,5,0,0,0,0,0,6,2] [] Required := by
  refine advance 12 14 ?_ step1244
  decide +kernel

theorem step725 : Forces 15 137 8 [1,3,0,0,0,0,5,7,0,0,0,0,6,2] [] Required := by
  refine priced 10002 [(294,p 0x75d7572d2816939544f2c518828c2),(294,p 0x75d757292814939344f2c518828c2),(147,p 0x75d657292814939344d2c518828c2),(245,p 0x75d655292814939144b24418820c2),(49,p 0x75d5d5292812939144b24418820c2),(246,p 0x75d5d529281293913cb24418820c2),(49,p 0x7595d525281293913cb1c318818c2)] ?_
  decide +kernel

theorem step1881 : Forces 15 137 10 [1,3,0,0,0,0,5,0,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524b94839344f34518828c2),(2,p 0x75d5cb524a9283913cd24418820c2),(2,p 0x75754a524990838f3491c318818c2)] ?_
  decide +kernel

end Pure15L137
