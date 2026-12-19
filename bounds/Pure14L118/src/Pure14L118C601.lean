import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18331 : Forces 14 118 10 [1,4,0,0,0,3,7,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step18332 : Forces 14 118 10 [1,4,9,0,0,3,7,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x175532108162108)] ?_
  decide +kernel

theorem step18333 : Forces 14 118 10 [1,4,0,9,0,3,7,0,0,0,0,6,2] [] Required := by
  refine priced 10006 [(179,p 0xdb6daa520e29062239483c618830c2),(119,p 0xdb6baa4a0e250622394824418820c2),(595,p 0xdb6baa4a0e25061e394824418820c2),(297,p 0xdb6ba64a0e25061e394824418820c2),(120,p 0xdb6aa64a0e25061e394824418820c2),(119,p 0xdb2aa64a0e21061e314824418820c2),(178,p 0x5494a418c6)] ?_
  decide +kernel

theorem step18334 : Forces 14 118 10 [1,4,0,0,9,3,7,0,0,0,0,6,2] [] Required := by
  refine priced 50 [(2,p 0xdb6dae520e29061482913c718838c2),(1,p 0x6d9553210710830d24318818c2),(1,p 0x6d7553210710830d24318818c2),(1,p 0x6d7553210710830d1c318818c2),(2,p 0x6d7553210710830b1c318818c2),(1,p 0x36baa89083891c318818c2),(5,p 0xbaa4a52)] ?_
  decide +kernel

theorem step18335 : Forces 14 118 10 [1,4,0,0,0,3,7,9,0,0,0,6,2] [] Required := by
  refine priced 10003 [(133,p 0xdb6d96940a49c524c4d13c618830c2),(399,p 0xdb6b94940a49c524c44f24418820c2),(199,p 0xdb6a94940949c4a4c44f24418820c2),(365,p 0x6db54a4a04a4e3cd24418820c2),(200,p 0x6db5494a04a4e3cd24418820c2),(432,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step65706 : Forces 14 118 12 [1,4,0,0,0,3,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step112508 : Forces 14 118 13 [1,4,11,0,0,3,7,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step150146 : Forces 14 118 14 [1,4,11,12,0,3,7,0,9,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step150147 : Forces 14 118 14 [1,4,11,12,13,3,7,0,9,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step150148 : Forces 14 118 14 [1,4,11,12,0,3,7,13,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step167978 : Forces 14 118 15 [1,4,11,12,0,3,7,0,9,13,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step167979 : Forces 14 118 15 [1,4,11,12,14,3,7,0,9,13,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step167980 : Forces 14 118 15 [1,4,11,12,0,3,7,14,9,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step167981 : Forces 14 118 15 [1,4,11,12,0,3,7,0,9,13,14,6,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step150149 : Forces 14 118 14 [1,4,11,12,0,3,7,0,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step167978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167979⟩, True.intro⟩, True.intro⟩, step167980⟩, True.intro⟩, True.intro⟩, step167981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150150 : Forces 14 118 14 [1,4,11,12,0,3,7,0,9,0,13,6,2] [] Required := by
  refine priced 4 [(1,p 0x17294926420e21061e2948)] ?_
  decide +kernel

theorem step112509 : Forces 14 118 13 [1,4,11,12,0,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step150146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150147⟩, True.intro⟩, True.intro⟩, step150148⟩, True.intro⟩, step150149⟩, step150150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112510 : Forces 14 118 13 [1,4,11,0,12,3,7,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step112511 : Forces 14 118 13 [1,4,11,0,0,3,7,12,9,0,0,6,2] [] Required := by
  refine priced 10003 [(313,p 0xdb6529229482268841842082102),(937,p 0xdb6529229481e68841842082102),(313,p 0xdae529229481e68841842082102),(625,p 0x65529491e2108)] ?_
  decide +kernel

theorem step150151 : Forces 14 118 14 [1,4,11,0,0,3,7,0,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step167982 : Forces 14 118 15 [1,4,11,13,0,3,7,0,9,12,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step167983 : Forces 14 118 15 [1,4,11,13,14,3,7,0,9,12,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step167984 : Forces 14 118 15 [1,4,11,13,0,3,7,14,9,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step185697 : Forces 14 118 18 [1,4,11,13,0,3,7,0,9,12,14,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1729071283111ca40c51852882942),(2,p 0x2a4a0e21061e3148),(2,p 0x4c841c314a)] ?_
  decide +kernel

theorem step185698 : Forces 14 118 18 [1,4,11,13,17,3,7,0,9,12,14,6,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step185699 : Forces 14 118 18 [1,4,11,13,0,3,7,17,9,12,14,6,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step183210 : Forces 14 118 17 [1,4,11,13,0,3,7,0,9,12,14,6,2] [] Required := by
  refine splitGap ?_ step185697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185698⟩, True.intro⟩, True.intro⟩, step185699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177582 : Forces 14 118 16 [1,4,11,13,0,3,7,0,9,12,14,6,2] [] Required := by
  refine advance 0 3 ?_ step183210
  decide +kernel

theorem step167985 : Forces 14 118 15 [1,4,11,13,0,3,7,0,9,12,14,6,2] [] Required := by
  refine advance 1 3 ?_ step177582
  decide +kernel

theorem step150152 : Forces 14 118 14 [1,4,11,13,0,3,7,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step167982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167983⟩, True.intro⟩, True.intro⟩, step167984⟩, True.intro⟩, True.intro⟩, step167985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150153 : Forces 14 118 14 [1,4,11,0,13,3,7,0,9,12,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step150154 : Forces 14 118 14 [1,4,11,0,0,3,7,13,9,12,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a1e68841842082102),(1,p 0x1b2d6a1e68841842082102),(2,p 0xd5ac7922106)] ?_
  decide +kernel

theorem step150155 : Forces 14 118 14 [1,4,11,0,0,3,7,0,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step112512 : Forces 14 118 13 [1,4,11,0,0,3,7,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step150151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150152⟩, step150153⟩, True.intro⟩, True.intro⟩, step150154⟩, True.intro⟩, True.intro⟩, step150155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112513 : Forces 14 118 13 [1,4,11,0,0,3,7,0,9,0,12,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step65707 : Forces 14 118 12 [1,4,11,0,0,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step112508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112509⟩, step112510⟩, True.intro⟩, True.intro⟩, step112511⟩, True.intro⟩, step112512⟩, step112513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112514 : Forces 14 118 13 [1,4,0,11,0,3,7,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150156 : Forces 14 118 14 [1,4,12,11,0,3,7,0,9,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step150157 : Forces 14 118 14 [1,4,12,11,13,3,7,0,9,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step150158 : Forces 14 118 14 [1,4,12,11,0,3,7,13,9,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step167986 : Forces 14 118 15 [1,4,12,11,0,3,7,0,9,13,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step167987 : Forces 14 118 15 [1,4,12,11,14,3,7,0,9,13,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step167988 : Forces 14 118 15 [1,4,12,11,0,3,7,14,9,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step167989 : Forces 14 118 15 [1,4,12,11,0,3,7,0,9,13,14,6,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step150159 : Forces 14 118 14 [1,4,12,11,0,3,7,0,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step167986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167987⟩, True.intro⟩, True.intro⟩, step167988⟩, True.intro⟩, True.intro⟩, step167989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150160 : Forces 14 118 14 [1,4,12,11,0,3,7,0,9,0,13,6,2] [] Required := by
  refine priced 5 [(1,p 0x1b2949264a0e21061e3148)] ?_
  decide +kernel

theorem step112515 : Forces 14 118 13 [1,4,12,11,0,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step150156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150157⟩, True.intro⟩, True.intro⟩, step150158⟩, True.intro⟩, step150159⟩, step150160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112516 : Forces 14 118 13 [1,4,0,11,12,3,7,0,9,0,0,6,2] [] Required := by
  refine priced 51 [(1,p 0x36d9aa497290714830941442083c718838c2),(2,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x36d9aa4952907148309414420834618830c2)] ?_
  decide +kernel

theorem step112517 : Forces 14 118 13 [1,4,0,11,0,3,7,12,9,0,0,6,2] [] Required := by
  refine priced 9999 [(58,p 0x36d9aa48b520528e29462649483c718838c2),(644,p 0xdb65a92294822394824418820c2),(760,p 0xdb6529229481e314824418820c2),(117,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step150161 : Forces 14 118 14 [1,4,0,11,0,3,7,0,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step167990 : Forces 14 118 15 [1,4,13,11,0,3,7,0,9,12,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step167991 : Forces 14 118 15 [1,4,13,11,14,3,7,0,9,12,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step167992 : Forces 14 118 15 [1,4,13,11,0,3,7,14,9,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step177583 : Forces 14 118 16 [1,4,13,11,0,3,7,0,9,12,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1729071283111ca40c51852882942),(2,p 0x2a4a0e21061e3148),(2,p 0x4c841c314a)] ?_
  decide +kernel

theorem step177584 : Forces 14 118 16 [1,4,13,11,15,3,7,0,9,12,14,6,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step177585 : Forces 14 118 16 [1,4,13,11,0,3,7,15,9,12,14,6,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step167993 : Forces 14 118 15 [1,4,13,11,0,3,7,0,9,12,14,6,2] [] Required := by
  refine splitGap ?_ step177583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177584⟩, True.intro⟩, True.intro⟩, step177585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150162 : Forces 14 118 14 [1,4,13,11,0,3,7,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step167990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167991⟩, True.intro⟩, True.intro⟩, step167992⟩, True.intro⟩, True.intro⟩, step167993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150163 : Forces 14 118 14 [1,4,0,11,13,3,7,0,9,12,0,6,2] [] Required := by
  refine priced 9997 [(256,p 0x1b356a1ab497290714830941442083c718838c2),(513,p 0x1b356a1ab4972907148309414420834618830c2)] ?_
  decide +kernel

theorem step150164 : Forces 14 118 14 [1,4,0,11,0,3,7,13,9,12,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x366ad42d692239482c418820c2),(715,p 0x366ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step150165 : Forces 14 118 14 [1,4,0,11,0,3,7,0,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step112518 : Forces 14 118 13 [1,4,0,11,0,3,7,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step150161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150162⟩, True.intro⟩, step150163⟩, True.intro⟩, True.intro⟩, step150164⟩, True.intro⟩, True.intro⟩, step150165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112519 : Forces 14 118 13 [1,4,0,11,0,3,7,0,9,0,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step65708 : Forces 14 118 12 [1,4,0,11,0,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step112514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112515⟩, True.intro⟩, step112516⟩, True.intro⟩, True.intro⟩, step112517⟩, True.intro⟩, step112518⟩, step112519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112520 : Forces 14 118 13 [1,4,0,0,11,3,7,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step112521 : Forces 14 118 13 [1,4,12,0,11,3,7,0,9,0,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0xdaa52924c841c2108),(1,p 0x3652944c841c2108),(2,p 0xd94a5084202108)] ?_
  decide +kernel

theorem step112522 : Forces 14 118 13 [1,4,0,12,11,3,7,0,9,0,0,6,2] [] Required := by
  refine priced 51 [(1,p 0x36d9aa497290714830941442083c718838c2),(2,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x36d9aa4952907148309414420834618830c2)] ?_
  decide +kernel

theorem step112523 : Forces 14 118 13 [1,4,0,0,11,3,7,12,9,0,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step112524 : Forces 14 118 13 [1,4,0,0,11,3,7,0,9,12,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step150166 : Forces 14 118 14 [1,4,0,0,11,3,7,0,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step150167 : Forces 14 118 14 [1,4,13,0,11,3,7,0,9,0,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step150168 : Forces 14 118 14 [1,4,0,13,11,3,7,0,9,0,12,6,2] [] Required := by
  refine priced 10002 [(222,p 0xd9aa497290714830941442083c618830c2),(222,p 0x6cd524b94838a4184a0a3c618830c2),(223,p 0x6cd524b94838a4184a0a34618830c2),(222,p 0x6cd524a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step150169 : Forces 14 118 14 [1,4,0,0,11,3,7,13,9,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step177586 : Forces 14 118 16 [1,4,0,0,11,3,7,0,9,13,12,6,2] [15] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step177587 : Forces 14 118 16 [1,4,15,0,11,3,7,0,9,13,12,6,2] [] Required := by
  refine collision 0 3 10 13 20 ?_
  decide +kernel

theorem step183211 : Forces 14 118 17 [1,4,0,15,11,3,7,0,9,13,12,6,2] [16] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step183212 : Forces 14 118 17 [1,4,16,15,11,3,7,0,9,13,12,6,2] [] Required := by
  refine collision 1 3 10 13 20 ?_
  decide +kernel

theorem step183213 : Forces 14 118 17 [1,4,0,15,11,3,7,16,9,13,12,6,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step177588 : Forces 14 118 16 [1,4,0,15,11,3,7,0,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step183211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177589 : Forces 14 118 16 [1,4,0,0,11,3,7,15,9,13,12,6,2] [] Required := by
  refine collision 6 9 9 12 31 ?_
  decide +kernel

theorem step167994 : Forces 14 118 15 [1,4,0,0,11,3,7,0,9,13,12,6,2] [] Required := by
  refine splitGap ?_ step177586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177587⟩, step177588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150170 : Forces 14 118 14 [1,4,0,0,11,3,7,0,9,13,12,6,2] [] Required := by
  refine advance 4 6 ?_ step167994
  decide +kernel

theorem step112525 : Forces 14 118 13 [1,4,0,0,11,3,7,0,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step150166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150167⟩, step150168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150169⟩, True.intro⟩, step150170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65709 : Forces 14 118 12 [1,4,0,0,11,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step112520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112521⟩, step112522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112523⟩, True.intro⟩, step112524⟩, step112525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65710 : Forces 14 118 12 [1,4,0,0,0,3,7,11,9,0,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x36d96a48a520528e44f24418820c2),(370,p 0x1b6ca524529044d24418820c2),(370,p 0x1b5ca52452903cd24418820c2),(371,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step112526 : Forces 14 118 13 [1,4,0,0,0,3,7,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step150171 : Forces 14 118 14 [1,4,12,0,0,3,7,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step167995 : Forces 14 118 15 [1,4,12,13,0,3,7,0,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step167996 : Forces 14 118 15 [1,4,12,13,14,3,7,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step167997 : Forces 14 118 15 [1,4,12,13,0,3,7,14,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step167998 : Forces 14 118 15 [1,4,12,13,0,3,7,0,9,11,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150172 : Forces 14 118 14 [1,4,12,13,0,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step167995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167996⟩, True.intro⟩, True.intro⟩, step167997⟩, True.intro⟩, True.intro⟩, step167998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150173 : Forces 14 118 14 [1,4,12,0,13,3,7,0,9,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step150174 : Forces 14 118 14 [1,4,12,0,0,3,7,13,9,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step150175 : Forces 14 118 14 [1,4,12,0,0,3,7,0,9,11,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e25061e68841842082102),(2,p 0x21081a2108)] ?_
  decide +kernel

theorem step112527 : Forces 14 118 13 [1,4,12,0,0,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step150171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150172⟩, step150173⟩, True.intro⟩, True.intro⟩, step150174⟩, True.intro⟩, True.intro⟩, step150175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150176 : Forces 14 118 14 [1,4,0,12,0,3,7,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step167999 : Forces 14 118 15 [1,4,13,12,0,3,7,0,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168000 : Forces 14 118 15 [1,4,13,12,14,3,7,0,9,11,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step168001 : Forces 14 118 15 [1,4,13,12,0,3,7,14,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step168002 : Forces 14 118 15 [1,4,13,12,0,3,7,0,9,11,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150177 : Forces 14 118 14 [1,4,13,12,0,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step167999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168000⟩, True.intro⟩, True.intro⟩, step168001⟩, True.intro⟩, True.intro⟩, step168002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150178 : Forces 14 118 14 [1,4,0,12,13,3,7,0,9,11,0,6,2] [] Required := by
  refine priced 9997 [(256,p 0x1b356a1ab497290714830941442083c718838c2),(513,p 0x1b356a1ab4972907148309414420834618830c2)] ?_
  decide +kernel

theorem step150179 : Forces 14 118 14 [1,4,0,12,0,3,7,13,9,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step150180 : Forces 14 118 14 [1,4,0,12,0,3,7,0,9,11,13,6,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step112528 : Forces 14 118 13 [1,4,0,12,0,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step150176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150177⟩, True.intro⟩, step150178⟩, True.intro⟩, True.intro⟩, step150179⟩, True.intro⟩, True.intro⟩, step150180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150181 : Forces 14 118 14 [1,4,0,0,12,3,7,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step150182 : Forces 14 118 14 [1,4,13,0,12,3,7,0,9,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a1ab497290714830941478e41862083102),(2,p 0x6ad644841c2108)] ?_
  decide +kernel

theorem step150183 : Forces 14 118 14 [1,4,0,13,12,3,7,0,9,11,0,6,2] [] Required := by
  refine priced 9997 [(256,p 0x1b356a1ab497290714830941442083c718838c2),(513,p 0x1b356a1ab4972907148309414420834618830c2)] ?_
  decide +kernel

theorem step150184 : Forces 14 118 14 [1,4,0,0,12,3,7,13,9,11,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step168003 : Forces 14 118 15 [1,4,0,0,12,3,7,0,9,11,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step168004 : Forces 14 118 15 [1,4,14,0,12,3,7,0,9,11,13,6,2] [] Required := by
  refine collision 0 3 10 12 19 ?_
  decide +kernel

theorem step168005 : Forces 14 118 15 [1,4,0,14,12,3,7,0,9,11,13,6,2] [] Required := by
  refine priced 8 [(1,p 0xa928389418420a2c418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step168006 : Forces 14 118 15 [1,4,0,0,12,3,7,14,9,11,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step150185 : Forces 14 118 14 [1,4,0,0,12,3,7,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step168003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168004⟩, step168005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112529 : Forces 14 118 13 [1,4,0,0,12,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step150181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150182⟩, step150183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150184⟩, True.intro⟩, True.intro⟩, step150185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112530 : Forces 14 118 13 [1,4,0,0,0,3,7,12,9,11,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad244f24418820c2)] ?_
  decide +kernel

theorem step112531 : Forces 14 118 13 [1,4,0,0,0,3,7,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step65711 : Forces 14 118 12 [1,4,0,0,0,3,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step112526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112527⟩, step112528⟩, step112529⟩, True.intro⟩, True.intro⟩, step112530⟩, True.intro⟩, True.intro⟩, step112531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112532 : Forces 14 118 13 [1,4,0,0,0,3,7,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step112533 : Forces 14 118 13 [1,4,12,0,0,3,7,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112534 : Forces 14 118 13 [1,4,0,12,0,3,7,0,9,0,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step150186 : Forces 14 118 14 [1,4,0,0,12,3,7,0,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step150187 : Forces 14 118 14 [1,4,13,0,12,3,7,0,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150188 : Forces 14 118 14 [1,4,0,13,12,3,7,0,9,0,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x365a924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step150189 : Forces 14 118 14 [1,4,0,0,12,3,7,13,9,0,11,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step150190 : Forces 14 118 14 [1,4,0,0,12,3,7,0,9,13,11,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step112535 : Forces 14 118 13 [1,4,0,0,12,3,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step150186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150187⟩, step150188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150189⟩, True.intro⟩, step150190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112536 : Forces 14 118 13 [1,4,0,0,0,3,7,12,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step112537 : Forces 14 118 13 [1,4,0,0,0,3,7,0,9,12,11,6,2] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step65712 : Forces 14 118 12 [1,4,0,0,0,3,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step112532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112533⟩, step112534⟩, step112535⟩, True.intro⟩, True.intro⟩, step112536⟩, True.intro⟩, step112537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34437 : Forces 14 118 11 [1,4,0,0,0,3,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step65706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65707⟩, step65708⟩, step65709⟩, True.intro⟩, True.intro⟩, step65710⟩, True.intro⟩, step65711⟩, step65712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18336 : Forces 14 118 10 [1,4,0,0,0,3,7,0,9,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step34437
  decide +kernel

theorem step65713 : Forces 14 118 12 [1,4,0,0,0,3,7,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step112538 : Forces 14 118 13 [1,4,11,0,0,3,7,0,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step112539 : Forces 14 118 13 [1,4,11,12,0,3,7,0,0,9,0,6,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(513,p 0x6cd5a8aaa4a0e21061e3148),(128,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step112540 : Forces 14 118 13 [1,4,11,0,12,3,7,0,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step112541 : Forces 14 118 13 [1,4,11,0,0,3,7,12,0,9,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x366ad454a4a04a4e25261e68841842082102),(1428,p 0x5ad625291a2108)] ?_
  decide +kernel

theorem step150191 : Forces 14 118 14 [1,4,11,0,0,3,7,0,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step168007 : Forces 14 118 15 [1,4,11,13,0,3,7,0,12,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168008 : Forces 14 118 15 [1,4,11,13,14,3,7,0,12,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step168009 : Forces 14 118 15 [1,4,11,13,0,3,7,14,12,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step168010 : Forces 14 118 15 [1,4,11,13,0,3,7,0,12,9,14,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step150192 : Forces 14 118 14 [1,4,11,13,0,3,7,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step168007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168008⟩, True.intro⟩, True.intro⟩, step168009⟩, True.intro⟩, True.intro⟩, step168010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150193 : Forces 14 118 14 [1,4,11,0,13,3,7,0,12,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step168011 : Forces 14 118 15 [1,4,11,0,0,3,7,13,12,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step168012 : Forces 14 118 15 [1,4,11,14,0,3,7,13,12,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step168013 : Forces 14 118 15 [1,4,11,0,14,3,7,13,12,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step168014 : Forces 14 118 15 [1,4,11,0,0,3,7,13,12,9,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step150194 : Forces 14 118 14 [1,4,11,0,0,3,7,13,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step168011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168012⟩, step168013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150195 : Forces 14 118 14 [1,4,11,0,0,3,7,0,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step112542 : Forces 14 118 13 [1,4,11,0,0,3,7,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step150191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150192⟩, step150193⟩, True.intro⟩, True.intro⟩, step150194⟩, True.intro⟩, True.intro⟩, step150195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112543 : Forces 14 118 13 [1,4,11,0,0,3,7,0,0,9,12,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xaaa4a0e21061e68841842082102),(1428,p 0x1521081a2108)] ?_
  decide +kernel

theorem step65714 : Forces 14 118 12 [1,4,11,0,0,3,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step112538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112539⟩, step112540⟩, True.intro⟩, True.intro⟩, step112541⟩, step112542⟩, True.intro⟩, step112543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112544 : Forces 14 118 13 [1,4,0,11,0,3,7,0,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112545 : Forces 14 118 13 [1,4,12,11,0,3,7,0,0,9,0,6,2] [] Required := by
  refine priced 4998 [(128,p 0x366ad46d529071483111ca40e51862883142),(513,p 0x6cd5a8aaa4a0e21061e3148),(128,p 0x6cd5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step112546 : Forces 14 118 13 [1,4,0,11,12,3,7,0,0,9,0,6,2] [] Required := by
  refine priced 20 [(2,p 0x1b356a2ea928389418420a2c418820c2),(1,p 0xd9ab5154c841c420c24418820c2)] ?_
  decide +kernel

theorem step112547 : Forces 14 118 13 [1,4,0,11,0,3,7,12,0,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a04a4e252622394824418820c2)] ?_
  decide +kernel

theorem step150196 : Forces 14 118 14 [1,4,0,11,0,3,7,0,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step168015 : Forces 14 118 15 [1,4,13,11,0,3,7,0,12,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168016 : Forces 14 118 15 [1,4,13,11,14,3,7,0,12,9,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step168017 : Forces 14 118 15 [1,4,13,11,0,3,7,14,12,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step168018 : Forces 14 118 15 [1,4,13,11,0,3,7,0,12,9,14,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step150197 : Forces 14 118 14 [1,4,13,11,0,3,7,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step168015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168016⟩, True.intro⟩, True.intro⟩, step168017⟩, True.intro⟩, True.intro⟩, step168018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150198 : Forces 14 118 14 [1,4,0,11,13,3,7,0,12,9,0,6,2] [] Required := by
  refine priced 9997 [(256,p 0x1b356a1ab497290714830941442083c718838c2),(513,p 0x1b356a1ab4972907148309414420834618830c2)] ?_
  decide +kernel

theorem step150199 : Forces 14 118 14 [1,4,0,11,0,3,7,13,12,9,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x366ad42d692239482c418820c2),(715,p 0x366ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step150200 : Forces 14 118 14 [1,4,0,11,0,3,7,0,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step112548 : Forces 14 118 13 [1,4,0,11,0,3,7,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step150196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150197⟩, True.intro⟩, step150198⟩, True.intro⟩, True.intro⟩, step150199⟩, True.intro⟩, True.intro⟩, step150200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112549 : Forces 14 118 13 [1,4,0,11,0,3,7,0,0,9,12,6,2] [] Required := by
  refine priced 10002 [(556,p 0xcaa4a0e250622394824418820c2),(555,p 0xbaa4a0e21061e394824418820c2),(556,p 0xaa6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step65715 : Forces 14 118 12 [1,4,0,11,0,3,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step112544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112545⟩, True.intro⟩, step112546⟩, True.intro⟩, True.intro⟩, step112547⟩, step112548⟩, True.intro⟩, step112549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112550 : Forces 14 118 13 [1,4,0,0,11,3,7,0,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step112551 : Forces 14 118 13 [1,4,12,0,11,3,7,0,0,9,0,6,2] [] Required := by
  refine priced 9999 [(625,p 0x366ad46d7290714830941478e41862083102),(208,p 0x6cd5a8aa6420e2106162106),(625,p 0xd96b51544841c2108)] ?_
  decide +kernel

theorem step112552 : Forces 14 118 13 [1,4,0,12,11,3,7,0,0,9,0,6,2] [] Required := by
  refine priced 20 [(2,p 0x1b356a2ea928389418420a2c418820c2),(1,p 0xd9ab5154c841c420c24418820c2)] ?_
  decide +kernel

theorem step112553 : Forces 14 118 13 [1,4,0,0,11,3,7,12,0,9,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x366ad46cb4a0524e29261292913c618830c2),(454,p 0x6cb5a8a92940d1c318818c2),(909,p 0x6cb5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step112554 : Forces 14 118 13 [1,4,0,0,11,3,7,0,12,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step112555 : Forces 14 118 13 [1,4,0,0,11,3,7,0,0,9,12,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step65716 : Forces 14 118 12 [1,4,0,0,11,3,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step112550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112551⟩, step112552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112553⟩, step112554⟩, True.intro⟩, step112555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65717 : Forces 14 118 12 [1,4,0,0,0,3,7,11,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step112556 : Forces 14 118 13 [1,4,0,0,0,3,7,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step150201 : Forces 14 118 14 [1,4,12,0,0,3,7,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step168019 : Forces 14 118 15 [1,4,12,13,0,3,7,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168020 : Forces 14 118 15 [1,4,12,13,14,3,7,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step168021 : Forces 14 118 15 [1,4,12,13,0,3,7,14,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step168022 : Forces 14 118 15 [1,4,12,13,0,3,7,0,11,9,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150202 : Forces 14 118 14 [1,4,12,13,0,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step168019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168020⟩, True.intro⟩, True.intro⟩, step168021⟩, True.intro⟩, True.intro⟩, step168022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150203 : Forces 14 118 14 [1,4,12,0,13,3,7,0,11,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step150204 : Forces 14 118 14 [1,4,12,0,0,3,7,13,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step150205 : Forces 14 118 14 [1,4,12,0,0,3,7,0,11,9,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e25061e68841842082102),(2,p 0x21081a2108)] ?_
  decide +kernel

theorem step112557 : Forces 14 118 13 [1,4,12,0,0,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step150201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150202⟩, step150203⟩, True.intro⟩, True.intro⟩, step150204⟩, True.intro⟩, True.intro⟩, step150205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150206 : Forces 14 118 14 [1,4,0,12,0,3,7,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step168023 : Forces 14 118 15 [1,4,13,12,0,3,7,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168024 : Forces 14 118 15 [1,4,13,12,14,3,7,0,11,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step168025 : Forces 14 118 15 [1,4,13,12,0,3,7,14,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step168026 : Forces 14 118 15 [1,4,13,12,0,3,7,0,11,9,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150207 : Forces 14 118 14 [1,4,13,12,0,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step168023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168024⟩, True.intro⟩, True.intro⟩, step168025⟩, True.intro⟩, True.intro⟩, step168026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150208 : Forces 14 118 14 [1,4,0,12,13,3,7,0,11,9,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x1b356a1ab497290714830941442083c618830c2),(384,p 0xd9ab50d5a4a928389418420a2c418820c2),(385,p 0x6cd5a85ad24c941c420c24418820c2)] ?_
  decide +kernel

theorem step150209 : Forces 14 118 14 [1,4,0,12,0,3,7,13,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step150210 : Forces 14 118 14 [1,4,0,12,0,3,7,0,11,9,13,6,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step112558 : Forces 14 118 13 [1,4,0,12,0,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step150206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150207⟩, True.intro⟩, step150208⟩, True.intro⟩, True.intro⟩, step150209⟩, True.intro⟩, True.intro⟩, step150210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150211 : Forces 14 118 14 [1,4,0,0,12,3,7,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step168027 : Forces 14 118 15 [1,4,13,0,12,3,7,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168028 : Forces 14 118 15 [1,4,13,14,12,3,7,0,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a9483894184a0a)] ?_
  decide +kernel

theorem step168029 : Forces 14 118 15 [1,4,13,0,12,3,7,14,11,9,0,6,2] [] Required := by
  refine priced 9999 [(625,p 0x1b356a1ab48b5a078c41862083102),(937,p 0x6cb5a82908)] ?_
  decide +kernel

theorem step168030 : Forces 14 118 15 [1,4,13,0,12,3,7,0,11,9,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step150212 : Forces 14 118 14 [1,4,13,0,12,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step168027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168029⟩, True.intro⟩, True.intro⟩, step168030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150213 : Forces 14 118 14 [1,4,0,13,12,3,7,0,11,9,0,6,2] [] Required := by
  refine priced 10003 [(385,p 0x1b356a1ab497290714830941442083c618830c2),(384,p 0xd9ab50d5a4a928389418420a2c418820c2),(385,p 0x6cd5a85ad24c941c420c24418820c2)] ?_
  decide +kernel

theorem step150214 : Forces 14 118 14 [1,4,0,0,12,3,7,13,11,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step150215 : Forces 14 118 14 [1,4,0,0,12,3,7,0,11,9,13,6,2] [] Required := by
  refine collision 4 7 9 11 22 ?_
  decide +kernel

theorem step112559 : Forces 14 118 13 [1,4,0,0,12,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step150211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150212⟩, step150213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150214⟩, True.intro⟩, True.intro⟩, step150215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112560 : Forces 14 118 13 [1,4,0,0,0,3,7,12,11,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad244f24418820c2)] ?_
  decide +kernel

theorem step112561 : Forces 14 118 13 [1,4,0,0,0,3,7,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step65718 : Forces 14 118 12 [1,4,0,0,0,3,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step112556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112557⟩, step112558⟩, step112559⟩, True.intro⟩, True.intro⟩, step112560⟩, True.intro⟩, True.intro⟩, step112561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65719 : Forces 14 118 12 [1,4,0,0,0,3,7,0,0,9,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0x1b54941c420c3cf24418820c2),(1429,p 0x154c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step34438 : Forces 14 118 11 [1,4,0,0,0,3,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step65713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65714⟩, step65715⟩, step65716⟩, True.intro⟩, True.intro⟩, step65717⟩, step65718⟩, True.intro⟩, step65719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18337 : Forces 14 118 10 [1,4,0,0,0,3,7,0,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step34438
  decide +kernel

theorem step18338 : Forces 14 118 10 [1,4,0,0,0,3,7,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(1081,p 0x6d74c941c4a0c3cf24418820c2),(270,p 0x6d74c841c420c3cd24418820c2),(541,p 0x5d54c841c420c3c91c318818c2),(270,p 0x154c842069218c6),(541,p 0x4a52)] ?_
  decide +kernel

theorem step9134 : Forces 14 118 9 [1,4,0,0,0,3,7,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18332⟩, step18333⟩, step18334⟩, True.intro⟩, True.intro⟩, step18335⟩, step18336⟩, step18337⟩, step18338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3809 : Forces 14 118 8 [1,4,0,0,0,3,7,0,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9134
  decide +kernel

theorem step18339 : Forces 14 118 10 [1,4,0,0,0,3,0,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
