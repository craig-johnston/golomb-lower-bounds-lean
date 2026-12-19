import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5354 : Forces 15 137 11 [1,3,0,0,0,9,6,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step5355 : Forces 15 137 11 [1,3,10,0,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52942108162108)] ?_
  decide +kernel

theorem step12192 : Forces 15 137 12 [1,3,0,10,0,9,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12193 : Forces 15 137 12 [1,3,11,10,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step12194 : Forces 15 137 12 [1,3,0,10,11,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(244,p 0xebae9ca4992d0714830a4144a083c718838c2),(81,p 0xebae9ca495290714830941442083c718838c2),(244,p 0xebae9ca495290714830941442083c618830c2),(325,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step12195 : Forces 15 137 12 [1,3,0,10,0,9,6,11,8,0,0,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xebae9ca48c5205a8e29462a49483c718838c2),(1111,p 0x3aeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step22372 : Forces 15 137 13 [1,3,0,10,0,9,6,0,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22373 : Forces 15 137 13 [1,3,12,10,0,9,6,0,8,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22374 : Forces 15 137 13 [1,3,0,10,12,9,6,0,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22375 : Forces 15 137 13 [1,3,0,10,0,9,6,12,8,11,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d42d692239482c518828c2),(666,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step22376 : Forces 15 137 13 [1,3,0,10,0,9,6,0,8,11,12,0,5,2] [] Required := by
  refine priced 10005 [(156,p 0x74e62c731439892e5a0e29062641483c718838c2),(157,p 0x74e62c731439892e5a0e29062641483c618830c2),(625,p 0x3a7316318a2a4a0e21061e314824418820c2),(312,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22377 : Forces 15 137 13 [1,3,0,10,0,9,6,0,8,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12196 : Forces 15 137 12 [1,3,0,10,0,9,6,0,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22373⟩, True.intro⟩, step22374⟩, True.intro⟩, True.intro⟩, step22375⟩, True.intro⟩, True.intro⟩, step22376⟩, step22377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12197 : Forces 15 137 12 [1,3,0,10,0,9,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 40 [(1,p 0xe9cc59d39492e5a0e29062641483c618830c2),(1,p 0xe9cc59d31492a520e25061e39482c518828c2),(3,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22378 : Forces 15 137 13 [1,3,0,10,0,9,6,0,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22379 : Forces 15 137 13 [1,3,12,10,0,9,6,0,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22380 : Forces 15 137 13 [1,3,0,10,12,9,6,0,8,0,0,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step22381 : Forces 15 137 13 [1,3,0,10,0,9,6,12,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step31339 : Forces 15 137 14 [1,3,0,10,0,9,6,0,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31340 : Forces 15 137 14 [1,3,13,10,0,9,6,0,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31341 : Forces 15 137 14 [1,3,0,10,13,9,6,0,8,12,0,11,5,2] [] Required := by
  refine priced 9998 [(145,p 0x1d396a1cb4992d0714830a4144a083c718838c2),(580,p 0xe9cb50c5a4a948389418420a2c518828c2),(289,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step31342 : Forces 15 137 14 [1,3,0,10,0,9,6,13,8,12,0,11,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d22d6826414834618830c2),(667,p 0x3a5ad42d691e314824418820c2),(333,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step31343 : Forces 15 137 14 [1,3,0,10,0,9,6,0,8,12,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22382 : Forces 15 137 13 [1,3,0,10,0,9,6,0,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step31339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31340⟩, True.intro⟩, step31341⟩, True.intro⟩, True.intro⟩, step31342⟩, True.intro⟩, True.intro⟩, step31343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22383 : Forces 15 137 13 [1,3,0,10,0,9,6,0,8,0,12,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step12198 : Forces 15 137 12 [1,3,0,10,0,9,6,0,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step22378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22379⟩, True.intro⟩, step22380⟩, True.intro⟩, True.intro⟩, step22381⟩, True.intro⟩, step22382⟩, step22383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5356 : Forces 15 137 11 [1,3,0,10,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12193⟩, True.intro⟩, step12194⟩, True.intro⟩, True.intro⟩, step12195⟩, True.intro⟩, step12196⟩, step12197⟩, step12198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12199 : Forces 15 137 12 [1,3,0,0,10,9,6,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step12200 : Forces 15 137 12 [1,3,11,0,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step12201 : Forces 15 137 12 [1,3,0,11,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine priced 9998 [(244,p 0xebae9ca4992d0714830a4144a083c718838c2),(81,p 0xebae9ca495290714830941442083c718838c2),(244,p 0xebae9ca495290714830941442083c618830c2),(325,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step12202 : Forces 15 137 12 [1,3,0,0,10,9,6,11,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step12203 : Forces 15 137 12 [1,3,0,0,10,9,6,0,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step22384 : Forces 15 137 13 [1,3,0,0,10,9,6,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22385 : Forces 15 137 13 [1,3,12,0,10,9,6,0,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22386 : Forces 15 137 13 [1,3,0,12,10,9,6,0,8,0,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x74e62ce9ca497290712830941442083c618830c2)] ?_
  decide +kernel

theorem step22387 : Forces 15 137 13 [1,3,0,0,10,9,6,12,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step22388 : Forces 15 137 13 [1,3,0,0,10,9,6,0,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x74e62c731439892e5a0e290612828f34618830c2),(277,p 0x74e62c731439892e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step22389 : Forces 15 137 13 [1,3,0,0,10,9,6,0,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12204 : Forces 15 137 12 [1,3,0,0,10,9,6,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step22384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22385⟩, step22386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22387⟩, True.intro⟩, step22388⟩, True.intro⟩, step22389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22390 : Forces 15 137 13 [1,3,0,0,10,9,6,0,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step22391 : Forces 15 137 13 [1,3,12,0,10,9,6,0,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22392 : Forces 15 137 13 [1,3,0,12,10,9,6,0,8,0,0,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step22393 : Forces 15 137 13 [1,3,0,0,10,9,6,12,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22394 : Forces 15 137 13 [1,3,0,0,10,9,6,0,8,12,0,11,5,2] [] Required := by
  refine priced 9997 [(526,p 0x3a72d439692e520e29061282913c618830c2),(1053,p 0x64b5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step22395 : Forces 15 137 13 [1,3,0,0,10,9,6,0,8,0,12,11,5,2] [] Required := by
  refine priced 10003 [(435,p 0x1d39492e520e29061282913c618830c2),(435,p 0xb94a493210710830d24318818c2),(869,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step12205 : Forces 15 137 12 [1,3,0,0,10,9,6,0,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step22390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22391⟩, step22392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22393⟩, True.intro⟩, step22394⟩, step22395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5357 : Forces 15 137 11 [1,3,0,0,10,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12200⟩, step12201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step12202⟩, True.intro⟩, step12203⟩, step12204⟩, step12205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5358 : Forces 15 137 11 [1,3,0,0,0,9,6,10,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step12206 : Forces 15 137 12 [1,3,0,0,0,9,6,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step12207 : Forces 15 137 12 [1,3,11,0,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step22396 : Forces 15 137 13 [1,3,0,11,0,9,6,0,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22397 : Forces 15 137 13 [1,3,12,11,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22398 : Forces 15 137 13 [1,3,0,11,12,9,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22399 : Forces 15 137 13 [1,3,0,11,0,9,6,12,8,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step22400 : Forces 15 137 13 [1,3,0,11,0,9,6,0,8,10,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step31344 : Forces 15 137 14 [1,3,0,11,0,9,6,0,8,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31345 : Forces 15 137 14 [1,3,13,11,0,9,6,0,8,10,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31346 : Forces 15 137 14 [1,3,0,11,13,9,6,0,8,10,0,12,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step31347 : Forces 15 137 14 [1,3,0,11,0,9,6,13,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31348 : Forces 15 137 14 [1,3,0,11,0,9,6,0,8,10,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22401 : Forces 15 137 13 [1,3,0,11,0,9,6,0,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step31344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31345⟩, True.intro⟩, step31346⟩, True.intro⟩, True.intro⟩, step31347⟩, True.intro⟩, True.intro⟩, step31348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12208 : Forces 15 137 12 [1,3,0,11,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22397⟩, True.intro⟩, step22398⟩, True.intro⟩, True.intro⟩, step22399⟩, True.intro⟩, True.intro⟩, step22400⟩, step22401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12209 : Forces 15 137 12 [1,3,0,0,11,9,6,0,8,10,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step12210 : Forces 15 137 12 [1,3,0,0,0,9,6,11,8,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step12211 : Forces 15 137 12 [1,3,0,0,0,9,6,0,8,10,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12212 : Forces 15 137 12 [1,3,0,0,0,9,6,0,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step5359 : Forces 15 137 11 [1,3,0,0,0,9,6,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12207⟩, step12208⟩, step12209⟩, True.intro⟩, True.intro⟩, step12210⟩, True.intro⟩, True.intro⟩, step12211⟩, step12212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12213 : Forces 15 137 12 [1,3,0,0,0,9,6,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step12214 : Forces 15 137 12 [1,3,11,0,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step12215 : Forces 15 137 12 [1,3,0,11,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0xe9cc59d39492e5a0e29062641483c618830c2),(322,p 0xe9cc5992d492a4a0e21061e314824418820c2),(323,p 0xe9cc5972d492a4a0e21061e314824418820c2),(322,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22402 : Forces 15 137 13 [1,3,0,0,11,9,6,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22403 : Forces 15 137 13 [1,3,12,0,11,9,6,0,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22404 : Forces 15 137 13 [1,3,0,12,11,9,6,0,8,0,10,0,5,2] [] Required := by
  refine priced 15 [(1,p 0x74e62ce9ca4972d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step22405 : Forces 15 137 13 [1,3,0,0,11,9,6,12,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step22406 : Forces 15 137 13 [1,3,0,0,11,9,6,0,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22407 : Forces 15 137 13 [1,3,0,0,11,9,6,0,8,0,10,12,5,2] [] Required := by
  refine priced 10003 [(159,p 0x1d39492e5a0e290612828f2c518828c2),(1270,p 0xc96a493250710830d24418820c2),(317,p 0xb96a493250710830b1c318818c2)] ?_
  decide +kernel

theorem step12216 : Forces 15 137 12 [1,3,0,0,11,9,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22403⟩, step22404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22405⟩, True.intro⟩, step22406⟩, True.intro⟩, step22407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12217 : Forces 15 137 12 [1,3,0,0,0,9,6,11,8,0,10,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step12218 : Forces 15 137 12 [1,3,0,0,0,9,6,0,8,11,10,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12219 : Forces 15 137 12 [1,3,0,0,0,9,6,0,8,0,10,11,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5360 : Forces 15 137 11 [1,3,0,0,0,9,6,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12214⟩, step12215⟩, step12216⟩, True.intro⟩, True.intro⟩, step12217⟩, True.intro⟩, step12218⟩, True.intro⟩, step12219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5361 : Forces 15 137 11 [1,3,0,0,0,9,6,0,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step2404 : Forces 15 137 10 [1,3,0,0,0,9,6,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5355⟩, step5356⟩, step5357⟩, True.intro⟩, True.intro⟩, step5358⟩, True.intro⟩, step5359⟩, step5360⟩, step5361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2405 : Forces 15 137 10 [1,3,0,0,0,0,6,9,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(464,p 0x3aeba62922d4814a3934cf2c518828c2),(28,p 0x3aeba62922d4814a39344f2c518828c2),(82,p 0x3aeb25a922d4814a39344f2c518828c2),(82,p 0x3aeb25a92294814a39344f2c518828c2),(82,p 0x3aeb25a92294814a39344d2c518828c2),(273,p 0x3aeae5a92294814a3933cb24418820c2),(191,p 0x1d757294914a4113cb24418820c2),(191,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step5362 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4b94839344f34518828c2),(2,p 0x3ae96b50b5a4a9283913cd24418820c2),(2,p 0x74b5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step12220 : Forces 15 137 12 [1,3,10,0,0,0,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a278c41852082902),(2,p 0x1d74b5a85ad254941c89e68841842082102),(2,p 0x3a5ad64c841c79a2108)] ?_
  decide +kernel

theorem step12221 : Forces 15 137 12 [1,3,10,11,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step22408 : Forces 15 137 13 [1,3,10,0,11,0,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22409 : Forces 15 137 13 [1,3,10,12,11,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22410 : Forces 15 137 13 [1,3,10,0,11,12,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step22411 : Forces 15 137 13 [1,3,10,0,11,0,6,12,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xc96b5863182108)] ?_
  decide +kernel

theorem step22412 : Forces 15 137 13 [1,3,10,0,11,0,6,0,8,9,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x74e62c731431892e520e4c831478a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step22413 : Forces 15 137 13 [1,3,10,0,11,0,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step12222 : Forces 15 137 12 [1,3,10,0,11,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22409⟩, True.intro⟩, step22410⟩, True.intro⟩, step22411⟩, True.intro⟩, True.intro⟩, step22412⟩, step22413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12223 : Forces 15 137 12 [1,3,10,0,0,11,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step12224 : Forces 15 137 12 [1,3,10,0,0,0,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step12225 : Forces 15 137 12 [1,3,10,0,0,0,6,0,8,9,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41caa278e41862083102),(416,p 0xe9cc58e62873125cb41caa278a41852082902)] ?_
  decide +kernel

theorem step12226 : Forces 15 137 12 [1,3,10,0,0,0,6,0,8,9,0,11,5,2] [] Required := by
  refine priced 9999 [(1176,p 0x74c5a85ad254941c89e58a41842082102),(589,p 0x16b59321071e6922106),(588,p 0x5ad621081e5922106),(588,p 0x16b5884207962108)] ?_
  decide +kernel

theorem step5363 : Forces 15 137 11 [1,3,10,0,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step12221⟩, step12222⟩, step12223⟩, True.intro⟩, step12224⟩, True.intro⟩, True.intro⟩, step12225⟩, step12226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12227 : Forces 15 137 12 [1,3,0,10,0,0,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c9a2394834518828c2),(2,p 0x1d74b5a85ad254941c89e314824418820c2),(2,p 0xe96b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12228 : Forces 15 137 12 [1,3,11,10,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x1d64b5a85ad254941c79a2948),(384,p 0x1d64b5a85ad24c841c79a2948),(385,p 0x1d5cb5a85ad24c841c79a2948),(769,p 0xeae5ad44c841c79a2948),(1154,p 0xeae5ad44c841c7962948),(1923,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step12229 : Forces 15 137 12 [1,3,0,10,11,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step12230 : Forces 15 137 12 [1,3,0,10,0,11,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step12231 : Forces 15 137 12 [1,3,0,10,0,0,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step12232 : Forces 15 137 12 [1,3,0,10,0,0,6,0,8,9,11,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e62873125cb41caa239483c618830c2),(1,p 0xe9cc58e62863125ca41c99e39482c518828c2),(1,p 0x3a731654941c89e314824418820c2)] ?_
  decide +kernel

theorem step22414 : Forces 15 137 13 [1,3,0,10,0,0,6,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c9a2394834518828c2),(2,p 0x74b5a85ad254941c89e314824418820c2),(2,p 0x16b59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step22415 : Forces 15 137 13 [1,3,12,10,0,0,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22416 : Forces 15 137 13 [1,3,0,10,12,0,6,0,8,9,0,11,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step22417 : Forces 15 137 13 [1,3,0,10,0,12,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step22418 : Forces 15 137 13 [1,3,0,10,0,0,6,12,8,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22419 : Forces 15 137 13 [1,3,0,10,0,0,6,0,8,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step12233 : Forces 15 137 12 [1,3,0,10,0,0,6,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step22414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22415⟩, True.intro⟩, step22416⟩, step22417⟩, True.intro⟩, step22418⟩, True.intro⟩, True.intro⟩, step22419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5364 : Forces 15 137 11 [1,3,0,10,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12228⟩, True.intro⟩, step12229⟩, step12230⟩, True.intro⟩, step12231⟩, True.intro⟩, True.intro⟩, step12232⟩, step12233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12234 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22420 : Forces 15 137 13 [1,3,11,0,10,0,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step22421 : Forces 15 137 13 [1,3,11,12,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step22422 : Forces 15 137 13 [1,3,11,0,10,12,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb4972d0714830941478e41862083102),(333,p 0x3a5ad64c841c2108),(333,p 0xe96b5884202108)] ?_
  decide +kernel

theorem step22423 : Forces 15 137 13 [1,3,11,0,10,0,6,12,8,9,0,0,5,2] [] Required := by
  refine priced 10001 [(96,p 0x75d396a1ab48b5a05ace54931478a41852082902),(385,p 0x3ae9cb50c5a45ad04c831468a41852082902),(1057,p 0x1d64b5a85ad244731458841842082102),(289,p 0xe96b5873182108)] ?_
  decide +kernel

theorem step22424 : Forces 15 137 13 [1,3,11,0,10,0,6,0,8,9,12,0,5,2] [] Required := by
  refine priced 10000 [(431,p 0x74e62c731439892e5a0e54931478c41862083102),(86,p 0x74e62c731439892e5a0e4c831478c41852082902),(173,p 0x74e62c731439892e520e4c831478a41852082902),(172,p 0x74e62c731431892e520e4c831478a41852082902)] ?_
  decide +kernel

theorem step22425 : Forces 15 137 13 [1,3,11,0,10,0,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step12235 : Forces 15 137 12 [1,3,11,0,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step22421⟩, True.intro⟩, step22422⟩, True.intro⟩, step22423⟩, True.intro⟩, True.intro⟩, step22424⟩, step22425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12236 : Forces 15 137 12 [1,3,0,11,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 9997 [(109,p 0xeba72d43969325a0e54a31449883c718838c2),(328,p 0xeba72d431692e520e4c831439882c518828c2),(55,p 0xeba6ad42d692a520e4c831439882c518828c2),(492,p 0xeba6ad42d692a520e4c731439882c518828c2),(54,p 0xeba62d42d692a520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step12237 : Forces 15 137 12 [1,3,0,0,10,11,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step12238 : Forces 15 137 12 [1,3,0,0,10,0,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step12239 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,9,11,0,5,2] [] Required := by
  refine priced 10000 [(429,p 0xe9cc58e62873125cb41ca92628f34618830c2),(142,p 0xe9cc58e62873125ca41c990628f34518828c2),(143,p 0xe9cc58e62873125ca41c990628f2c518828c2),(143,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step22426 : Forces 15 137 13 [1,3,0,0,10,0,6,0,8,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step22427 : Forces 15 137 13 [1,3,12,0,10,0,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22428 : Forces 15 137 13 [1,3,0,12,10,0,6,0,8,9,0,11,5,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d431692a520e4c831439882c518828c2),(477,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step22429 : Forces 15 137 13 [1,3,0,0,10,12,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 14 18 ?_
  decide +kernel

theorem step22430 : Forces 15 137 13 [1,3,0,0,10,0,6,12,8,9,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22431 : Forces 15 137 13 [1,3,0,0,10,0,6,0,8,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step12240 : Forces 15 137 12 [1,3,0,0,10,0,6,0,8,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step22426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22427⟩, step22428⟩, True.intro⟩, step22429⟩, True.intro⟩, step22430⟩, True.intro⟩, True.intro⟩, step22431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5365 : Forces 15 137 11 [1,3,0,0,10,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12235⟩, step12236⟩, True.intro⟩, step12237⟩, True.intro⟩, step12238⟩, True.intro⟩, True.intro⟩, step12239⟩, step12240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12241 : Forces 15 137 12 [1,3,0,0,0,10,6,0,8,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step12242 : Forces 15 137 12 [1,3,11,0,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step22432 : Forces 15 137 13 [1,3,0,11,0,10,6,0,8,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22433 : Forces 15 137 13 [1,3,12,11,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step22434 : Forces 15 137 13 [1,3,0,11,12,10,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22435 : Forces 15 137 13 [1,3,0,11,0,10,6,12,8,9,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step22436 : Forces 15 137 13 [1,3,0,11,0,10,6,0,8,9,12,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x74e62c731439892e5a0e290622394834618830c2),(333,p 0x74e62c731431892e520e25061e39482c518828c2),(167,p 0x1d318b2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step22437 : Forces 15 137 13 [1,3,0,11,0,10,6,0,8,9,0,12,5,2] [] Required := by
  refine collision 8 10 11 13 17 ?_
  decide +kernel

theorem step12243 : Forces 15 137 12 [1,3,0,11,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step22432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22433⟩, True.intro⟩, step22434⟩, True.intro⟩, True.intro⟩, step22435⟩, True.intro⟩, True.intro⟩, step22436⟩, step22437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12244 : Forces 15 137 12 [1,3,0,0,11,10,6,0,8,9,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step12245 : Forces 15 137 12 [1,3,0,0,0,10,6,11,8,9,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step12246 : Forces 15 137 12 [1,3,0,0,0,10,6,0,8,9,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12247 : Forces 15 137 12 [1,3,0,0,0,10,6,0,8,9,0,11,5,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step5366 : Forces 15 137 11 [1,3,0,0,0,10,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step12241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12242⟩, step12243⟩, step12244⟩, True.intro⟩, True.intro⟩, step12245⟩, True.intro⟩, True.intro⟩, step12246⟩, step12247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5367 : Forces 15 137 11 [1,3,0,0,0,0,6,10,8,9,0,0,5,2] [] Required := by
  refine priced 10000 [(196,p 0x1d74e5a872d2316816b3954cf2c518828c2),(392,p 0x1d74e5a862d22d6816b3954cf2c518828c2),(1177,p 0x3ab96b50f34b24318818c2)] ?_
  decide +kernel

theorem step5368 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,9,10,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x1d398b1cc50e624b96839544f34518828c2),(313,p 0x1d398b1cc50c624b94839344f34518828c2),(313,p 0x1d398b1cc50c624b94839344f2c518828c2),(624,p 0x631818c6)] ?_
  decide +kernel

theorem step5369 : Forces 15 137 11 [1,3,0,0,0,0,6,0,8,9,0,10,5,2] [] Required := by
  refine collision 8 10 11 14 17 ?_
  decide +kernel

theorem step2406 : Forces 15 137 10 [1,3,0,0,0,0,6,0,8,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5363⟩, step5364⟩, step5365⟩, step5366⟩, True.intro⟩, step5367⟩, True.intro⟩, True.intro⟩, step5368⟩, step5369⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
