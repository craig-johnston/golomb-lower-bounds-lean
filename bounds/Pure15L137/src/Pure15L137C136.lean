import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5306 : Forces 15 137 11 [1,3,0,0,0,8,6,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step5307 : Forces 15 137 11 [1,3,10,0,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step12052 : Forces 15 137 12 [1,3,0,10,0,8,6,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step12053 : Forces 15 137 12 [1,3,11,10,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step12054 : Forces 15 137 12 [1,3,0,10,11,8,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 9998 [(244,p 0xebae9ca4992d0714830a4144a083c718838c2),(81,p 0xebae9ca495290714830941442083c718838c2),(244,p 0xebae9ca495290714830941442083c618830c2),(325,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step12055 : Forces 15 137 12 [1,3,0,10,0,8,6,11,9,0,0,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xebae9ca48c5205a8e29462a49483c718838c2),(1111,p 0x3aeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step22219 : Forces 15 137 13 [1,3,0,10,0,8,6,0,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22220 : Forces 15 137 13 [1,3,12,10,0,8,6,0,9,11,0,0,5,2] [] Required := by
  refine priced 9999 [(119,p 0x75d396a1cb4972d0714831320a40e51872883942),(238,p 0x75d396a1cb49729071483111ca40e51862883142),(714,p 0xeba5ad42d692a4a0e21061e3148),(477,p 0xeae5ad44c841c314a)] ?_
  decide +kernel

theorem step22221 : Forces 15 137 13 [1,3,0,10,12,8,6,0,9,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22222 : Forces 15 137 13 [1,3,0,10,0,8,6,12,9,11,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0xeba72d42d692239482c518828c2),(666,p 0xeba5ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step22223 : Forces 15 137 13 [1,3,0,10,0,8,6,0,9,11,12,0,5,2] [] Required := by
  refine priced 10005 [(156,p 0x74e62c731439892e5a0e29062641483c718838c2),(157,p 0x74e62c731439892e5a0e29062641483c618830c2),(625,p 0x3a7316318a2a4a0e21061e314824418820c2),(312,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step31242 : Forces 15 137 14 [1,3,0,10,0,8,6,0,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31243 : Forces 15 137 14 [1,3,13,10,0,8,6,0,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31244 : Forces 15 137 14 [1,3,0,10,13,8,6,0,9,11,0,12,5,2] [] Required := by
  refine priced 42 [(2,p 0x1d396a1cb4972907148309414420834618830c2),(1,p 0x74d5a862d254a41c4a0c2c518828c2),(1,p 0x74c5a85ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step31245 : Forces 15 137 14 [1,3,0,10,0,8,6,13,9,11,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31246 : Forces 15 137 14 [1,3,0,10,0,8,6,0,9,11,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22224 : Forces 15 137 13 [1,3,0,10,0,8,6,0,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step31242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31243⟩, True.intro⟩, step31244⟩, True.intro⟩, True.intro⟩, step31245⟩, True.intro⟩, True.intro⟩, step31246⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12056 : Forces 15 137 12 [1,3,0,10,0,8,6,0,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22220⟩, True.intro⟩, step22221⟩, True.intro⟩, True.intro⟩, step22222⟩, True.intro⟩, True.intro⟩, step22223⟩, step22224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12057 : Forces 15 137 12 [1,3,0,10,0,8,6,0,9,0,11,0,5,2] [] Required := by
  refine priced 40 [(1,p 0xe9cc59d39492e5a0e29062641483c618830c2),(1,p 0xe9cc59d31492a520e25061e39482c518828c2),(3,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22225 : Forces 15 137 13 [1,3,0,10,0,8,6,0,9,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22226 : Forces 15 137 13 [1,3,12,10,0,8,6,0,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22227 : Forces 15 137 13 [1,3,0,10,12,8,6,0,9,0,0,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step22228 : Forces 15 137 13 [1,3,0,10,0,8,6,12,9,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step31247 : Forces 15 137 14 [1,3,0,10,0,8,6,0,9,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31248 : Forces 15 137 14 [1,3,13,10,0,8,6,0,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31249 : Forces 15 137 14 [1,3,0,10,13,8,6,0,9,12,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31250 : Forces 15 137 14 [1,3,0,10,0,8,6,13,9,12,0,11,5,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d22d6826414834618830c2),(667,p 0x3a5ad42d691e314824418820c2),(333,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step31251 : Forces 15 137 14 [1,3,0,10,0,8,6,0,9,12,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22229 : Forces 15 137 13 [1,3,0,10,0,8,6,0,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step31247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31248⟩, True.intro⟩, step31249⟩, True.intro⟩, True.intro⟩, step31250⟩, True.intro⟩, True.intro⟩, step31251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22230 : Forces 15 137 13 [1,3,0,10,0,8,6,0,9,0,12,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step12058 : Forces 15 137 12 [1,3,0,10,0,8,6,0,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step22225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22226⟩, True.intro⟩, step22227⟩, True.intro⟩, True.intro⟩, step22228⟩, True.intro⟩, step22229⟩, step22230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5308 : Forces 15 137 11 [1,3,0,10,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step12052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12053⟩, True.intro⟩, step12054⟩, True.intro⟩, True.intro⟩, step12055⟩, True.intro⟩, step12056⟩, step12057⟩, step12058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5309 : Forces 15 137 11 [1,3,0,0,10,8,6,0,9,0,0,0,5,2] [] Required := by
  refine priced 10000 [(476,p 0x1d75d39492e5a0e29061282913c718838c2),(238,p 0xebab94a493250710830b1c318818c2),(715,p 0x7595ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step5310 : Forces 15 137 11 [1,3,0,0,0,8,6,10,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step12059 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step12060 : Forces 15 137 12 [1,3,11,0,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step22231 : Forces 15 137 13 [1,3,0,11,0,8,6,0,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31252 : Forces 15 137 14 [1,3,12,11,0,8,6,0,9,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x75d396a18b49729071283111ca40c51852882942),(2,p 0xeba5ad42d692a4a0e21061e3148),(2,p 0x3a5ad64c841c314a)] ?_
  decide +kernel

theorem step31253 : Forces 15 137 14 [1,3,12,11,13,8,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step31254 : Forces 15 137 14 [1,3,12,11,0,8,6,13,9,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31255 : Forces 15 137 14 [1,3,12,11,0,8,6,0,9,10,13,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step31256 : Forces 15 137 14 [1,3,12,11,0,8,6,0,9,10,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step22232 : Forces 15 137 13 [1,3,12,11,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step31252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31253⟩, True.intro⟩, True.intro⟩, step31254⟩, True.intro⟩, True.intro⟩, step31255⟩, step31256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22233 : Forces 15 137 13 [1,3,0,11,12,8,6,0,9,10,0,0,5,2] [] Required := by
  refine priced 10000 [(214,p 0x75d396a1cb4972d0714830a4144a083c718838c2),(72,p 0x75d396a18b497290714830941442083c718838c2),(500,p 0x3ae9cb50c5a4b948389418420a34518828c2),(71,p 0x3ae9cb50c5a4a948389418420a34518828c2)] ?_
  decide +kernel

theorem step22234 : Forces 15 137 13 [1,3,0,11,0,8,6,12,9,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d6822394834518828c2),(2,p 0xeba5ad42d691e314824418820c2),(2,p 0x74b5ac314a1c318818c2)] ?_
  decide +kernel

theorem step22235 : Forces 15 137 13 [1,3,0,11,0,8,6,0,9,10,12,0,5,2] [] Required := by
  refine priced 10005 [(156,p 0x74e62c731439892e5a0e29062641483c718838c2),(157,p 0x74e62c731439892e5a0e29062641483c618830c2),(625,p 0x3a7316318a2a4a0e21061e314824418820c2),(312,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22236 : Forces 15 137 13 [1,3,0,11,0,8,6,0,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step12061 : Forces 15 137 12 [1,3,0,11,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22232⟩, True.intro⟩, step22233⟩, True.intro⟩, True.intro⟩, step22234⟩, True.intro⟩, True.intro⟩, step22235⟩, step22236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12062 : Forces 15 137 12 [1,3,0,0,11,8,6,0,9,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step12063 : Forces 15 137 12 [1,3,0,0,0,8,6,11,9,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad044f34518828c2),(2,p 0x1d74b5a85ad23cd24418820c2),(2,p 0x3a5ad63491c318818c2)] ?_
  decide +kernel

theorem step12064 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,10,11,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step22237 : Forces 15 137 13 [1,3,0,0,0,8,6,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step22238 : Forces 15 137 13 [1,3,12,0,0,8,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step31257 : Forces 15 137 14 [1,3,0,12,0,8,6,0,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31258 : Forces 15 137 14 [1,3,13,12,0,8,6,0,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31259 : Forces 15 137 14 [1,3,0,12,13,8,6,0,9,10,0,11,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step31260 : Forces 15 137 14 [1,3,0,12,0,8,6,13,9,10,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step31261 : Forces 15 137 14 [1,3,0,12,0,8,6,0,9,10,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22239 : Forces 15 137 13 [1,3,0,12,0,8,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step31257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31258⟩, True.intro⟩, step31259⟩, True.intro⟩, True.intro⟩, step31260⟩, True.intro⟩, True.intro⟩, step31261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22240 : Forces 15 137 13 [1,3,0,0,12,8,6,0,9,10,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step22241 : Forces 15 137 13 [1,3,0,0,0,8,6,12,9,10,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step22242 : Forces 15 137 13 [1,3,0,0,0,8,6,0,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step12065 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step22237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22238⟩, step22239⟩, step22240⟩, True.intro⟩, True.intro⟩, step22241⟩, True.intro⟩, True.intro⟩, step22242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5311 : Forces 15 137 11 [1,3,0,0,0,8,6,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step12059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12060⟩, step12061⟩, step12062⟩, True.intro⟩, True.intro⟩, step12063⟩, True.intro⟩, True.intro⟩, step12064⟩, step12065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12066 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step12067 : Forces 15 137 12 [1,3,11,0,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step12068 : Forces 15 137 12 [1,3,0,11,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22243 : Forces 15 137 13 [1,3,0,0,11,8,6,0,9,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step22244 : Forces 15 137 13 [1,3,12,0,11,8,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 10006 [(455,p 0x74e62ce9ca4972d0714830941488e41872083902),(227,p 0x3a73165cb524992838841858841842082102),(227,p 0xe9cc5972d49264a0e2106162106),(455,p 0x1d318b2e52924c841c2108)] ?_
  decide +kernel

theorem step22245 : Forces 15 137 13 [1,3,0,12,11,8,6,0,9,0,10,0,5,2] [] Required := by
  refine priced 10000 [(323,p 0x74e62ce9ca4972d0716830a4144a0844718838c2),(322,p 0x74e62ce9ca497290714830941442083c718838c2)] ?_
  decide +kernel

theorem step22246 : Forces 15 137 13 [1,3,0,0,11,8,6,12,9,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step22247 : Forces 15 137 13 [1,3,0,0,11,8,6,0,9,12,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x74e62c731439892e5a0e290612828f34618830c2),(277,p 0x74e62c731439892e520e250610828f2c518828c2)] ?_
  decide +kernel

theorem step22248 : Forces 15 137 13 [1,3,0,0,11,8,6,0,9,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step12069 : Forces 15 137 12 [1,3,0,0,11,8,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step22243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22244⟩, step22245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22246⟩, True.intro⟩, step22247⟩, True.intro⟩, step22248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12070 : Forces 15 137 12 [1,3,0,0,0,8,6,11,9,0,10,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step12071 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,11,10,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step12072 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,0,10,11,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5312 : Forces 15 137 11 [1,3,0,0,0,8,6,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step12066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12067⟩, step12068⟩, step12069⟩, True.intro⟩, True.intro⟩, step12070⟩, True.intro⟩, step12071⟩, True.intro⟩, step12072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12073 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step12074 : Forces 15 137 12 [1,3,11,0,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step22249 : Forces 15 137 13 [1,3,0,11,0,8,6,0,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22250 : Forces 15 137 13 [1,3,12,11,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step22251 : Forces 15 137 13 [1,3,0,11,12,8,6,0,9,0,0,10,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step22252 : Forces 15 137 13 [1,3,0,11,0,8,6,12,9,0,0,10,5,2] [] Required := by
  refine priced 9996 [(45,p 0x3ae9ca48e5205a8e2d462a494834618830c2),(270,p 0x3ae98a48b520528e294626414834618830c2),(1036,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step31262 : Forces 15 137 14 [1,3,0,11,0,8,6,0,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31263 : Forces 15 137 14 [1,3,13,11,0,8,6,0,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31264 : Forces 15 137 14 [1,3,0,11,13,8,6,0,9,12,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step31265 : Forces 15 137 14 [1,3,0,11,0,8,6,13,9,12,0,10,5,2] [] Required := by
  refine priced 10004 [(385,p 0x74e5a872d22d6826414834618830c2),(641,p 0x3a62d42d691e314824418820c2),(512,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step31266 : Forces 15 137 14 [1,3,0,11,0,8,6,0,9,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22253 : Forces 15 137 13 [1,3,0,11,0,8,6,0,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step31262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31263⟩, True.intro⟩, step31264⟩, True.intro⟩, True.intro⟩, step31265⟩, True.intro⟩, True.intro⟩, step31266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22254 : Forces 15 137 13 [1,3,0,11,0,8,6,0,9,0,12,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step12075 : Forces 15 137 12 [1,3,0,11,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step22249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22250⟩, True.intro⟩, step22251⟩, True.intro⟩, True.intro⟩, step22252⟩, True.intro⟩, step22253⟩, step22254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22255 : Forces 15 137 13 [1,3,0,0,11,8,6,0,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250610828f34518828c2),(2,p 0x3ab96a495250710830d24418820c2),(2,p 0x1754a52499083891c318818c2)] ?_
  decide +kernel

theorem step22256 : Forces 15 137 13 [1,3,12,0,11,8,6,0,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step22257 : Forces 15 137 13 [1,3,0,12,11,8,6,0,9,0,0,10,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step22258 : Forces 15 137 13 [1,3,0,0,11,8,6,12,9,0,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0xeba62922d4814a38f34518828c2),(2,p 0x7572d4914a40d24418820c2),(2,p 0x2ea94a4891c318818c2)] ?_
  decide +kernel

theorem step22259 : Forces 15 137 13 [1,3,0,0,11,8,6,0,9,12,0,10,5,2] [] Required := by
  refine priced 9997 [(526,p 0x3a72d439692e520e29061282913c618830c2),(1053,p 0x64b5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step22260 : Forces 15 137 13 [1,3,0,0,11,8,6,0,9,0,12,10,5,2] [] Required := by
  refine priced 10003 [(435,p 0x1d39492e520e29061282913c618830c2),(435,p 0xb94a493210710830d24318818c2),(869,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step12076 : Forces 15 137 12 [1,3,0,0,11,8,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step22255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22256⟩, step22257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22258⟩, True.intro⟩, step22259⟩, step22260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12077 : Forces 15 137 12 [1,3,0,0,0,8,6,11,9,0,0,10,5,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step22261 : Forces 15 137 13 [1,3,0,0,0,8,6,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step22262 : Forces 15 137 13 [1,3,12,0,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step31267 : Forces 15 137 14 [1,3,0,12,0,8,6,0,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31268 : Forces 15 137 14 [1,3,13,12,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step31269 : Forces 15 137 14 [1,3,0,12,13,8,6,0,9,11,0,10,5,2] [] Required := by
  refine priced 9999 [(208,p 0x1d396a1cb4992d0714830a4144a083c718838c2),(209,p 0x1d396a1cb497290714830941442083c718838c2),(416,p 0xe9cb50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step31270 : Forces 15 137 14 [1,3,0,12,0,8,6,13,9,11,0,10,5,2] [] Required := by
  refine priced 10004 [(385,p 0x74e5a872d22d6826414834618830c2),(641,p 0x3a62d42d691e314824418820c2),(512,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step31271 : Forces 15 137 14 [1,3,0,12,0,8,6,0,9,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22263 : Forces 15 137 13 [1,3,0,12,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step31267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31268⟩, True.intro⟩, step31269⟩, True.intro⟩, True.intro⟩, step31270⟩, True.intro⟩, True.intro⟩, step31271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22264 : Forces 15 137 13 [1,3,0,0,12,8,6,0,9,11,0,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step22265 : Forces 15 137 13 [1,3,0,0,0,8,6,12,9,11,0,10,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step22266 : Forces 15 137 13 [1,3,0,0,0,8,6,0,9,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step12078 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step22261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22262⟩, step22263⟩, step22264⟩, True.intro⟩, True.intro⟩, step22265⟩, True.intro⟩, True.intro⟩, step22266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12079 : Forces 15 137 12 [1,3,0,0,0,8,6,0,9,0,11,10,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step5313 : Forces 15 137 11 [1,3,0,0,0,8,6,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step12073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12074⟩, step12075⟩, step12076⟩, True.intro⟩, True.intro⟩, step12077⟩, True.intro⟩, step12078⟩, step12079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2396 : Forces 15 137 10 [1,3,0,0,0,8,6,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5307⟩, step5308⟩, step5309⟩, True.intro⟩, True.intro⟩, step5310⟩, True.intro⟩, step5311⟩, step5312⟩, step5313⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
