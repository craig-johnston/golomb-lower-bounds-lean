import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4930 : Forces 15 137 11 [1,3,0,0,0,6,8,0,9,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c4a0c44f34518828c2),(2,p 0x3aeae5a9254941c420c3cd24418820c2),(2,p 0x1d5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step4931 : Forces 15 137 11 [1,3,10,0,0,6,8,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step10974 : Forces 15 137 12 [1,3,0,10,0,6,8,0,9,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step10975 : Forces 15 137 12 [1,3,11,10,0,6,8,0,9,0,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step10976 : Forces 15 137 12 [1,3,0,10,11,6,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xebae9ca49729071483094144a083c718838c2),(1,p 0x75d74c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step10977 : Forces 15 137 12 [1,3,0,10,0,6,8,11,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step20566 : Forces 15 137 13 [1,3,0,10,0,6,8,0,9,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20567 : Forces 15 137 13 [1,3,12,10,0,6,8,0,9,11,0,0,5,2] [] Required := by
  refine priced 4998 [(128,p 0x75d396a1cb49729071483111ca40e51872883942),(513,p 0xeba5ad42d692a4a0e21061e3148),(128,p 0x7572d6a26420e21061a2948)] ?_
  decide +kernel

theorem step20568 : Forces 15 137 13 [1,3,0,10,12,6,8,0,9,11,0,0,5,2] [] Required := by
  refine priced 10005 [(333,p 0x75d396a1cb4992d0716830a4144a083c718838c2),(334,p 0x75d396a1cb495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step20569 : Forces 15 137 13 [1,3,0,10,0,6,8,12,9,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20570 : Forces 15 137 13 [1,3,0,10,0,6,8,0,9,11,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step30426 : Forces 15 137 14 [1,3,0,10,0,6,8,0,9,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30427 : Forces 15 137 14 [1,3,13,10,0,6,8,0,9,11,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step30428 : Forces 15 137 14 [1,3,0,10,13,6,8,0,9,11,0,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step30429 : Forces 15 137 14 [1,3,0,10,0,6,8,13,9,11,0,12,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e5a86ad22d6826414834618830c2),(625,p 0x3a62d42d691e394824418820c2),(625,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30430 : Forces 15 137 14 [1,3,0,10,0,6,8,0,9,11,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20571 : Forces 15 137 13 [1,3,0,10,0,6,8,0,9,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step30426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30427⟩, True.intro⟩, step30428⟩, True.intro⟩, True.intro⟩, step30429⟩, True.intro⟩, True.intro⟩, step30430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10978 : Forces 15 137 12 [1,3,0,10,0,6,8,0,9,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step20566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20567⟩, True.intro⟩, step20568⟩, True.intro⟩, True.intro⟩, step20569⟩, True.intro⟩, True.intro⟩, step20570⟩, step20571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10979 : Forces 15 137 12 [1,3,0,10,0,6,8,0,9,0,11,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20572 : Forces 15 137 13 [1,3,0,10,0,6,8,0,9,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20573 : Forces 15 137 13 [1,3,12,10,0,6,8,0,9,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step20574 : Forces 15 137 13 [1,3,0,10,12,6,8,0,9,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20575 : Forces 15 137 13 [1,3,0,10,0,6,8,12,9,0,0,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a),(1667,p 0x5294)] ?_
  decide +kernel

theorem step30431 : Forces 15 137 14 [1,3,0,10,0,6,8,0,9,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30432 : Forces 15 137 14 [1,3,13,10,0,6,8,0,9,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30433 : Forces 15 137 14 [1,3,0,10,13,6,8,0,9,12,0,11,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step30434 : Forces 15 137 14 [1,3,0,10,0,6,8,13,9,12,0,11,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30435 : Forces 15 137 14 [1,3,0,10,0,6,8,0,9,12,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20576 : Forces 15 137 13 [1,3,0,10,0,6,8,0,9,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step30431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30432⟩, True.intro⟩, step30433⟩, True.intro⟩, True.intro⟩, step30434⟩, True.intro⟩, True.intro⟩, step30435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20577 : Forces 15 137 13 [1,3,0,10,0,6,8,0,9,0,12,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step10980 : Forces 15 137 12 [1,3,0,10,0,6,8,0,9,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step20572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20573⟩, True.intro⟩, step20574⟩, True.intro⟩, True.intro⟩, step20575⟩, True.intro⟩, step20576⟩, step20577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4932 : Forces 15 137 11 [1,3,0,10,0,6,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10975⟩, True.intro⟩, step10976⟩, True.intro⟩, True.intro⟩, step10977⟩, True.intro⟩, step10978⟩, step10979⟩, step10980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4933 : Forces 15 137 11 [1,3,0,0,10,6,8,0,9,0,0,0,5,2] [] Required := by
  refine priced 10006 [(417,p 0x1d75d39492e5a0e29061282913c718838c2),(139,p 0x1d75d39492e5a0e290612829134618830c2),(277,p 0xebab94a493250710830b1c318818c2),(209,p 0x75954a52499083891c318818c2),(208,p 0x1d65529491084091c318818c2)] ?_
  decide +kernel

theorem step4934 : Forces 15 137 11 [1,3,0,0,0,6,8,10,9,0,0,0,5,2] [] Required := by
  refine priced 10002 [(952,p 0xebab96a48a520528e44f24418820c2),(477,p 0x75d5cb52452903cd24418820c2),(476,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step10981 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x1d74b5a85ad254941c420c3cd24418820c2),(2,p 0x1d2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step10982 : Forces 15 137 12 [1,3,11,0,0,6,8,0,9,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step20578 : Forces 15 137 13 [1,3,0,11,0,6,8,0,9,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20579 : Forces 15 137 13 [1,3,12,11,0,6,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 9999 [(119,p 0x75d396a1cb4972d0714831320a40e51872883942),(238,p 0x75d396a1cb49729071483111ca40e51862883142),(714,p 0xeba5ad42d692a4a0e21061e3148),(477,p 0xeae5ad44c841c314a)] ?_
  decide +kernel

theorem step20580 : Forces 15 137 13 [1,3,0,11,12,6,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 10005 [(333,p 0x75d396a1cb4992d0716830a4144a083c718838c2),(334,p 0x75d396a1cb495290714830941442083c718838c2)] ?_
  decide +kernel

theorem step20581 : Forces 15 137 13 [1,3,0,11,0,6,8,12,9,10,0,0,5,2] [] Required := by
  refine priced 7 [(1,p 0xeba62d42d691e39482c418820c2)] ?_
  decide +kernel

theorem step20582 : Forces 15 137 13 [1,3,0,11,0,6,8,0,9,10,12,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x74e62c731439892e5a0e290626414834618830c2),(303,p 0x74e62c731439892e520e290622394834618830c2),(757,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step20583 : Forces 15 137 13 [1,3,0,11,0,6,8,0,9,10,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10983 : Forces 15 137 12 [1,3,0,11,0,6,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step20578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20579⟩, True.intro⟩, step20580⟩, True.intro⟩, True.intro⟩, step20581⟩, True.intro⟩, True.intro⟩, step20582⟩, step20583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10984 : Forces 15 137 12 [1,3,0,0,11,6,8,0,9,10,0,0,5,2] [] Required := by
  refine priced 102 [(1,p 0xeba72d439692e5a0e29061282913c718838c2),(5,p 0xeba72d439692e5a0e290612828f34618830c2),(1,p 0xeba72d439692e520e290612828f34618830c2),(2,p 0x74b5ac990838b1c318818c2),(1,p 0x74b5ac99083891c318818c2),(2,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step10985 : Forces 15 137 12 [1,3,0,0,0,6,8,11,9,10,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step10986 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,10,11,0,5,2] [] Required := by
  refine priced 9998 [(251,p 0xe9cc58e62873125cb41c5a0c4cf34618830c2),(407,p 0xe9cc58e62873125ca41c520c44f34618830c2),(282,p 0x74e62c631454941c4a0c3cb24418820c2),(32,p 0x74c62c42103491c318818c2)] ?_
  decide +kernel

theorem step20584 : Forces 15 137 13 [1,3,0,0,0,6,8,0,9,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step20585 : Forces 15 137 13 [1,3,12,0,0,6,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step30436 : Forces 15 137 14 [1,3,0,12,0,6,8,0,9,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30437 : Forces 15 137 14 [1,3,13,12,0,6,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step30438 : Forces 15 137 14 [1,3,0,12,13,6,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step30439 : Forces 15 137 14 [1,3,0,12,0,6,8,13,9,10,0,11,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e5a86ad22d6826414834618830c2),(625,p 0x3a62d42d691e394824418820c2),(625,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30440 : Forces 15 137 14 [1,3,0,12,0,6,8,0,9,10,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20586 : Forces 15 137 13 [1,3,0,12,0,6,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step30436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30437⟩, True.intro⟩, step30438⟩, True.intro⟩, True.intro⟩, step30439⟩, True.intro⟩, True.intro⟩, step30440⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20587 : Forces 15 137 13 [1,3,0,0,12,6,8,0,9,10,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step20588 : Forces 15 137 13 [1,3,0,0,0,6,8,12,9,10,0,11,5,2] [] Required := by
  refine priced 9 [(1,p 0x74d5a85ad244f24418820c2),(1,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step20589 : Forces 15 137 13 [1,3,0,0,0,6,8,0,9,10,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step10987 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step20584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20585⟩, step20586⟩, step20587⟩, True.intro⟩, True.intro⟩, step20588⟩, True.intro⟩, True.intro⟩, step20589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4935 : Forces 15 137 11 [1,3,0,0,0,6,8,0,9,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10982⟩, step10983⟩, step10984⟩, True.intro⟩, True.intro⟩, step10985⟩, True.intro⟩, True.intro⟩, step10986⟩, step10987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10988 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step10989 : Forces 15 137 12 [1,3,11,0,0,6,8,0,9,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step10990 : Forces 15 137 12 [1,3,0,11,0,6,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step10991 : Forces 15 137 12 [1,3,0,0,11,6,8,0,9,0,10,0,5,2] [] Required := by
  refine priced 10003 [(521,p 0xe9cc59d39492e5a0e29061282913c718838c2),(104,p 0x74e62cb94a493250710830b1c318818c2),(313,p 0x74e62cb94a493210710830b1c318818c2),(312,p 0x3a63165ca52499083891c318818c2)] ?_
  decide +kernel

theorem step10992 : Forces 15 137 12 [1,3,0,0,0,6,8,11,9,0,10,0,5,2] [] Required := by
  refine priced 9997 [(217,p 0xe9cc59d394918a40b51c5a8c5513c618830c2),(1087,p 0x3a73165cb52452903cd24418820c2),(218,p 0x398c2e52923c91c318818c2)] ?_
  decide +kernel

theorem step10993 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,11,10,0,5,2] [] Required := by
  refine priced 68 [(3,p 0xe9cc58e62873125cb41c520c4cf34618830c2),(1,p 0xe9cc58e62873125ca41c520c44f34618830c2),(1,p 0x74e62c631454941c420c3cd24418820c2),(1,p 0x74e62c631454941c420c3cb24418820c2),(1,p 0x3a731654941c420c3cb24418820c2)] ?_
  decide +kernel

theorem step10994 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,0,10,11,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step4936 : Forces 15 137 11 [1,3,0,0,0,6,8,0,9,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step10988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10989⟩, step10990⟩, step10991⟩, True.intro⟩, True.intro⟩, step10992⟩, True.intro⟩, step10993⟩, True.intro⟩, step10994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10995 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step10996 : Forces 15 137 12 [1,3,11,0,0,6,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step20590 : Forces 15 137 13 [1,3,0,11,0,6,8,0,9,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20591 : Forces 15 137 13 [1,3,12,11,0,6,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step20592 : Forces 15 137 13 [1,3,0,11,12,6,8,0,9,0,0,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x3ae9aa497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step20593 : Forces 15 137 13 [1,3,0,11,0,6,8,12,9,0,0,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae529229481e314824418820c2),(1666,p 0x5ca528294a),(1667,p 0x5294)] ?_
  decide +kernel

theorem step30441 : Forces 15 137 14 [1,3,0,11,0,6,8,0,9,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30442 : Forces 15 137 14 [1,3,13,11,0,6,8,0,9,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30443 : Forces 15 137 14 [1,3,0,11,13,6,8,0,9,12,0,10,5,2] [] Required := by
  refine priced 10004 [(455,p 0x1d396a1cb4972907148309414420834618830c2),(151,p 0xe9cb50e5a4a948389418420a34618830c2),(455,p 0x3a5ad454941c420c24418820c2)] ?_
  decide +kernel

theorem step30444 : Forces 15 137 14 [1,3,0,11,0,6,8,13,9,12,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step30445 : Forces 15 137 14 [1,3,0,11,0,6,8,0,9,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20594 : Forces 15 137 13 [1,3,0,11,0,6,8,0,9,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step30441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30442⟩, True.intro⟩, step30443⟩, True.intro⟩, True.intro⟩, step30444⟩, True.intro⟩, True.intro⟩, step30445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20595 : Forces 15 137 13 [1,3,0,11,0,6,8,0,9,0,12,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step10997 : Forces 15 137 12 [1,3,0,11,0,6,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step20590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20591⟩, True.intro⟩, step20592⟩, True.intro⟩, True.intro⟩, step20593⟩, True.intro⟩, step20594⟩, step20595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10998 : Forces 15 137 12 [1,3,0,0,11,6,8,0,9,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step10999 : Forces 15 137 12 [1,3,0,0,0,6,8,11,9,0,0,10,5,2] [] Required := by
  refine priced 10002 [(952,p 0x3ac96a48a520528e44f24418820c2),(477,p 0x1d5cb52452903cd24418820c2),(476,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step20596 : Forces 15 137 13 [1,3,0,0,0,6,8,0,9,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step20597 : Forces 15 137 13 [1,3,12,0,0,6,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step30446 : Forces 15 137 14 [1,3,0,12,0,6,8,0,9,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step30447 : Forces 15 137 14 [1,3,13,12,0,6,8,0,9,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step30448 : Forces 15 137 14 [1,3,0,12,13,6,8,0,9,11,0,10,5,2] [] Required := by
  refine priced 68 [(1,p 0x1d396a1cb4992d0714830a4144a083c618830c2),(4,p 0xe9cb50e5a4b94838a4184a0a3c618830c2),(1,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step30449 : Forces 15 137 14 [1,3,0,12,0,6,8,13,9,11,0,10,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e5a86ad22d6826414834618830c2),(625,p 0x3a62d42d691e394824418820c2),(625,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step30450 : Forces 15 137 14 [1,3,0,12,0,6,8,0,9,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step20598 : Forces 15 137 13 [1,3,0,12,0,6,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step30446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30447⟩, True.intro⟩, step30448⟩, True.intro⟩, True.intro⟩, step30449⟩, True.intro⟩, True.intro⟩, step30450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20599 : Forces 15 137 13 [1,3,0,0,12,6,8,0,9,11,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step20600 : Forces 15 137 13 [1,3,0,0,0,6,8,12,9,11,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20601 : Forces 15 137 13 [1,3,0,0,0,6,8,0,9,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step11000 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step20596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20597⟩, step20598⟩, step20599⟩, True.intro⟩, True.intro⟩, step20600⟩, True.intro⟩, True.intro⟩, step20601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11001 : Forces 15 137 12 [1,3,0,0,0,6,8,0,9,0,11,10,5,2] [] Required := by
  refine priced 10001 [(395,p 0x3a629254941c4a0c44f2c418820c2),(921,p 0x325a924c941c420c3cd24418820c2),(131,p 0x2e5a924c941c420c3cd24318818c2),(132,p 0x2e5a924c941c420c3cb1c318818c2),(132,p 0x2e52924c841c420c3cb1c318818c2),(131,p 0x17294926420e3cb1c318818c2)] ?_
  decide +kernel

theorem step4937 : Forces 15 137 11 [1,3,0,0,0,6,8,0,9,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step10995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10996⟩, step10997⟩, step10998⟩, True.intro⟩, True.intro⟩, step10999⟩, True.intro⟩, step11000⟩, step11001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2324 : Forces 15 137 10 [1,3,0,0,0,6,8,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4931⟩, step4932⟩, step4933⟩, True.intro⟩, True.intro⟩, step4934⟩, True.intro⟩, step4935⟩, step4936⟩, step4937⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
