import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34502 : Forces 14 118 11 [1,4,0,0,0,3,9,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step65834 : Forces 14 118 12 [1,4,10,0,0,3,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step150246 : Forces 14 118 14 [1,4,10,11,0,3,9,0,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step150247 : Forces 14 118 14 [1,4,10,11,13,3,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step150248 : Forces 14 118 14 [1,4,10,11,0,3,9,13,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step150249 : Forces 14 118 14 [1,4,10,11,0,3,9,0,7,13,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab49529071483111ca40c51862883142),(2308,p 0xb5ac4210),(769,p 0x5ad6)] ?_
  decide +kernel

theorem step150250 : Forces 14 118 14 [1,4,10,11,0,3,9,0,7,0,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step112632 : Forces 14 118 13 [1,4,10,11,0,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step150246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150247⟩, True.intro⟩, True.intro⟩, step150248⟩, True.intro⟩, step150249⟩, step150250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65835 : Forces 14 118 12 [1,4,10,11,0,3,9,0,7,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step112632
  decide +kernel

theorem step65836 : Forces 14 118 12 [1,4,10,0,11,3,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step65837 : Forces 14 118 12 [1,4,10,0,0,3,9,11,7,0,0,6,2] [] Required := by
  refine priced 10000 [(370,p 0xdb6529229482268841842082102),(741,p 0xdb6529229481e68841842082102),(370,p 0xdae529229481e68841842082102),(371,p 0x6d529491a2108),(370,p 0x5d529491a2108),(371,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step65838 : Forces 14 118 12 [1,4,10,0,0,3,9,0,7,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step65839 : Forces 14 118 12 [1,4,10,0,0,3,9,0,7,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step34503 : Forces 14 118 11 [1,4,10,0,0,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step65834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65835⟩, step65836⟩, True.intro⟩, True.intro⟩, step65837⟩, True.intro⟩, step65838⟩, step65839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65840 : Forces 14 118 12 [1,4,0,10,0,3,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150251 : Forces 14 118 14 [1,4,11,10,0,3,9,0,7,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step150252 : Forces 14 118 14 [1,4,11,10,13,3,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step150253 : Forces 14 118 14 [1,4,11,10,0,3,9,13,7,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step168040 : Forces 14 118 15 [1,4,11,10,0,3,9,0,7,13,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168041 : Forces 14 118 15 [1,4,11,10,14,3,9,0,7,13,0,6,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step168042 : Forces 14 118 15 [1,4,11,10,0,3,9,14,7,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step168043 : Forces 14 118 15 [1,4,11,10,0,3,9,0,7,13,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150254 : Forces 14 118 14 [1,4,11,10,0,3,9,0,7,13,0,6,2] [] Required := by
  refine splitGap ?_ step168040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168041⟩, True.intro⟩, True.intro⟩, step168042⟩, True.intro⟩, True.intro⟩, step168043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150255 : Forces 14 118 14 [1,4,11,10,0,3,9,0,7,0,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step112633 : Forces 14 118 13 [1,4,11,10,0,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step150251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150252⟩, True.intro⟩, True.intro⟩, step150253⟩, True.intro⟩, step150254⟩, step150255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65841 : Forces 14 118 12 [1,4,11,10,0,3,9,0,7,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step112633
  decide +kernel

theorem step65842 : Forces 14 118 12 [1,4,0,10,11,3,9,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(53,p 0x36d9aa49729071483094144a083c718838c2),(210,p 0x36d9aa49729071483094144a083c618830c2),(53,p 0x36d9aa497290712830941442083c618830c2),(526,p 0x1b6cd524b948389418420a34518828c2),(53,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step65843 : Forces 14 118 12 [1,4,0,10,0,3,9,11,7,0,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x36d9aa48d520528e294626414834618830c2),(584,p 0xdb65a9229481e314824418820c2),(416,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step65844 : Forces 14 118 12 [1,4,0,10,0,3,9,0,7,11,0,6,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step150256 : Forces 14 118 14 [1,4,0,10,0,3,9,0,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150257 : Forces 14 118 14 [1,4,13,10,0,3,9,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150258 : Forces 14 118 14 [1,4,0,10,13,3,9,0,7,0,11,6,2] [] Required := by
  refine priced 9997 [(476,p 0xd9aa497290714830941442083c618830c2),(159,p 0x6cd524a928389418420a34518828c2),(317,p 0x6cd524a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step150259 : Forces 14 118 14 [1,4,0,10,0,3,9,13,7,0,11,6,2] [] Required := by
  refine priced 10000 [(110,p 0xd9aa48b520528e29462641483c618830c2),(1099,p 0x365a9229481e394824418820c2),(329,p 0x1729491e314824418820c2)] ?_
  decide +kernel

theorem step150260 : Forces 14 118 14 [1,4,0,10,0,3,9,0,7,13,11,6,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step112634 : Forces 14 118 13 [1,4,0,10,0,3,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step150256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150257⟩, True.intro⟩, step150258⟩, True.intro⟩, True.intro⟩, step150259⟩, True.intro⟩, step150260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65845 : Forces 14 118 12 [1,4,0,10,0,3,9,0,7,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step112634
  decide +kernel

theorem step34504 : Forces 14 118 11 [1,4,0,10,0,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step65840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65841⟩, True.intro⟩, step65842⟩, True.intro⟩, True.intro⟩, step65843⟩, True.intro⟩, step65844⟩, step65845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65846 : Forces 14 118 12 [1,4,0,0,10,3,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step65847 : Forces 14 118 12 [1,4,11,0,10,3,9,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa497290714830941478e41862083102),(666,p 0x3652944c841c2108),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step65848 : Forces 14 118 12 [1,4,0,11,10,3,9,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(53,p 0x36d9aa49729071483094144a083c718838c2),(210,p 0x36d9aa49729071483094144a083c618830c2),(53,p 0x36d9aa497290712830941442083c618830c2),(526,p 0x1b6cd524b948389418420a34518828c2),(53,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step65849 : Forces 14 118 12 [1,4,0,0,10,3,9,11,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step65850 : Forces 14 118 12 [1,4,0,0,10,3,9,0,7,11,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0x366ad435692e520e290612828f3c618830c2),(196,p 0x366ad435692a520e250610828f24418820c2),(392,p 0x6cb5a899083891c318818c2),(785,p 0x5ad6)] ?_
  decide +kernel

theorem step168044 : Forces 14 118 15 [1,4,0,0,10,3,9,0,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step168045 : Forces 14 118 15 [1,4,14,0,10,3,9,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168046 : Forces 14 118 15 [1,4,0,14,10,3,9,0,7,0,11,6,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step168047 : Forces 14 118 15 [1,4,0,0,10,3,9,14,7,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step168048 : Forces 14 118 15 [1,4,0,0,10,3,9,0,7,14,11,6,2] [] Required := by
  refine priced 9999 [(1176,p 0x2a4a0e250610828f2c418820c2),(589,p 0x1084091c318818c2)] ?_
  decide +kernel

theorem step150261 : Forces 14 118 14 [1,4,0,0,10,3,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step168044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168045⟩, step168046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168047⟩, True.intro⟩, step168048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112635 : Forces 14 118 13 [1,4,0,0,10,3,9,0,7,0,11,6,2] [] Required := by
  refine advance 4 6 ?_ step150261
  decide +kernel

theorem step65851 : Forces 14 118 12 [1,4,0,0,10,3,9,0,7,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step112635
  decide +kernel

theorem step34505 : Forces 14 118 11 [1,4,0,0,10,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step65846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65847⟩, step65848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65849⟩, True.intro⟩, step65850⟩, step65851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34506 : Forces 14 118 11 [1,4,0,0,0,3,9,10,7,0,0,6,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step65852 : Forces 14 118 12 [1,4,0,0,0,3,9,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step150262 : Forces 14 118 14 [1,4,11,0,0,3,9,0,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step168049 : Forces 14 118 15 [1,4,11,13,0,3,9,0,7,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168050 : Forces 14 118 15 [1,4,11,13,14,3,9,0,7,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step168051 : Forces 14 118 15 [1,4,11,13,0,3,9,14,7,10,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad4356916b4131ca40c51862883142),(833,p 0x366ad42d691e3148)] ?_
  decide +kernel

theorem step168052 : Forces 14 118 15 [1,4,11,13,0,3,9,0,7,10,14,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step150263 : Forces 14 118 14 [1,4,11,13,0,3,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step168049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168050⟩, True.intro⟩, True.intro⟩, step168051⟩, True.intro⟩, True.intro⟩, step168052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150264 : Forces 14 118 14 [1,4,11,0,13,3,9,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step150265 : Forces 14 118 14 [1,4,11,0,0,3,9,13,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad42d691e68841842082102),(2,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step150266 : Forces 14 118 14 [1,4,11,0,0,3,9,0,7,10,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e25061e68841842082102),(2,p 0x21081a2108)] ?_
  decide +kernel

theorem step112636 : Forces 14 118 13 [1,4,11,0,0,3,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step150262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150263⟩, step150264⟩, True.intro⟩, True.intro⟩, step150265⟩, True.intro⟩, True.intro⟩, step150266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65853 : Forces 14 118 12 [1,4,11,0,0,3,9,0,7,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step112636
  decide +kernel

theorem step65854 : Forces 14 118 12 [1,4,0,11,0,3,9,0,7,10,0,6,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step65855 : Forces 14 118 12 [1,4,0,0,11,3,9,0,7,10,0,6,2] [] Required := by
  refine priced 10001 [(598,p 0x366ad435692e520e290612828f34618830c2),(257,p 0x366ad435692a520e250610828f24418820c2),(42,p 0x6cb5a899083891c318818c2),(385,p 0x1b2d6a1084091c318818c2)] ?_
  decide +kernel

theorem step65856 : Forces 14 118 12 [1,4,0,0,0,3,9,11,7,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step65857 : Forces 14 118 12 [1,4,0,0,0,3,9,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step34507 : Forces 14 118 11 [1,4,0,0,0,3,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step65852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65853⟩, step65854⟩, step65855⟩, True.intro⟩, True.intro⟩, step65856⟩, True.intro⟩, True.intro⟩, step65857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65858 : Forces 14 118 12 [1,4,0,0,0,3,9,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step65859 : Forces 14 118 12 [1,4,11,0,0,3,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step150267 : Forces 14 118 14 [1,4,0,11,0,3,9,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150268 : Forces 14 118 14 [1,4,13,11,0,3,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step150269 : Forces 14 118 14 [1,4,0,11,13,3,9,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step168053 : Forces 14 118 15 [1,4,0,11,0,3,9,13,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168054 : Forces 14 118 15 [1,4,14,11,0,3,9,13,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step168055 : Forces 14 118 15 [1,4,0,11,14,3,9,13,7,0,10,6,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step168056 : Forces 14 118 15 [1,4,0,11,0,3,9,13,7,14,10,6,2] [] Required := by
  refine collision 5 9 9 13 32 ?_
  decide +kernel

theorem step150270 : Forces 14 118 14 [1,4,0,11,0,3,9,13,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step168053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168054⟩, True.intro⟩, step168055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150271 : Forces 14 118 14 [1,4,0,11,0,3,9,0,7,13,10,6,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step112637 : Forces 14 118 13 [1,4,0,11,0,3,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150268⟩, True.intro⟩, step150269⟩, True.intro⟩, True.intro⟩, step150270⟩, True.intro⟩, step150271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65860 : Forces 14 118 12 [1,4,0,11,0,3,9,0,7,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step112637
  decide +kernel

theorem step150272 : Forces 14 118 14 [1,4,0,0,11,3,9,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step150273 : Forces 14 118 14 [1,4,13,0,11,3,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step177591 : Forces 14 118 16 [1,4,0,13,11,3,9,0,7,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step177592 : Forces 14 118 16 [1,4,15,13,11,3,9,0,7,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step177593 : Forces 14 118 16 [1,4,0,13,11,3,9,15,7,0,10,6,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step177594 : Forces 14 118 16 [1,4,0,13,11,3,9,0,7,15,10,6,2] [] Required := by
  refine priced 10001 [(417,p 0xa928389418420a34518828c2),(833,p 0xa928389418420a2c418820c2)] ?_
  decide +kernel

theorem step168057 : Forces 14 118 15 [1,4,0,13,11,3,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step177591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177593⟩, True.intro⟩, step177594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150274 : Forces 14 118 14 [1,4,0,13,11,3,9,0,7,0,10,6,2] [] Required := by
  refine advance 4 6 ?_ step168057
  decide +kernel

theorem step150275 : Forces 14 118 14 [1,4,0,0,11,3,9,13,7,0,10,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48d1c318818c2)] ?_
  decide +kernel

theorem step150276 : Forces 14 118 14 [1,4,0,0,11,3,9,0,7,13,10,6,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step112638 : Forces 14 118 13 [1,4,0,0,11,3,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step150272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150273⟩, step150274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150275⟩, True.intro⟩, step150276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65861 : Forces 14 118 12 [1,4,0,0,11,3,9,0,7,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step112638
  decide +kernel

theorem step65862 : Forces 14 118 12 [1,4,0,0,0,3,9,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step65863 : Forces 14 118 12 [1,4,0,0,0,3,9,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step34508 : Forces 14 118 11 [1,4,0,0,0,3,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step65858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65859⟩, step65860⟩, step65861⟩, True.intro⟩, True.intro⟩, step65862⟩, True.intro⟩, step65863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18351 : Forces 14 118 10 [1,4,0,0,0,3,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step34502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34503⟩, step34504⟩, step34505⟩, True.intro⟩, True.intro⟩, step34506⟩, True.intro⟩, step34507⟩, step34508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34509 : Forces 14 118 11 [1,4,0,0,0,3,0,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step65864 : Forces 14 118 12 [1,4,10,0,0,3,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step112639 : Forces 14 118 13 [1,4,10,11,0,3,0,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step112640 : Forces 14 118 13 [1,4,10,11,12,3,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step112641 : Forces 14 118 13 [1,4,10,11,0,3,12,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step112642 : Forces 14 118 13 [1,4,10,11,0,3,0,9,7,12,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1b356a1ab48c5a0a9473111ca40c51862883142),(666,p 0x365ad4448398314a)] ?_
  decide +kernel

theorem step112643 : Forces 14 118 13 [1,4,10,11,0,3,0,9,7,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52923c7398314a)] ?_
  decide +kernel

theorem step65865 : Forces 14 118 12 [1,4,10,11,0,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step112639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112640⟩, True.intro⟩, step112641⟩, True.intro⟩, True.intro⟩, step112642⟩, step112643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65866 : Forces 14 118 12 [1,4,10,0,11,3,0,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step65867 : Forces 14 118 12 [1,4,10,0,0,3,11,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step65868 : Forces 14 118 12 [1,4,10,0,0,3,0,9,7,11,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e62678c41862083102),(527,p 0x1b356a16b49324e61e68841842082102)] ?_
  decide +kernel

theorem step65869 : Forces 14 118 12 [1,4,10,0,0,3,0,9,7,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52923c73986922106)] ?_
  decide +kernel

theorem step34510 : Forces 14 118 11 [1,4,10,0,0,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step65864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65865⟩, step65866⟩, True.intro⟩, step65867⟩, True.intro⟩, True.intro⟩, step65868⟩, step65869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65870 : Forces 14 118 12 [1,4,0,10,0,3,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65871 : Forces 14 118 12 [1,4,11,10,0,3,0,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step65872 : Forces 14 118 12 [1,4,0,10,11,3,0,9,7,0,0,6,2] [] Required := by
  refine priced 5002 [(238,p 0x36d9aa48d520a94730939449c83c618830c2),(159,p 0x36d9aa48b520992730839439c834618830c2)] ?_
  decide +kernel

theorem step65873 : Forces 14 118 12 [1,4,0,10,0,3,11,9,7,0,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x36d9aa48d520528e294626414834618830c2),(584,p 0xdb65a9229481e314824418820c2),(416,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step65874 : Forces 14 118 12 [1,4,0,10,0,3,0,9,7,11,0,6,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435691ab41528e622414834618830c2),(2,p 0x1b356a16b49324e61e314824418820c2),(1,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step112644 : Forces 14 118 13 [1,4,0,10,0,3,0,9,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112645 : Forces 14 118 13 [1,4,12,10,0,3,0,9,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112646 : Forces 14 118 13 [1,4,0,10,12,3,0,9,7,0,11,6,2] [] Required := by
  refine priced 9996 [(333,p 0xd9aa48d520b94730939449c834618830c2),(500,p 0xd9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step150277 : Forces 14 118 14 [1,4,0,10,0,3,12,9,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150278 : Forces 14 118 14 [1,4,13,10,0,3,12,9,7,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150279 : Forces 14 118 14 [1,4,0,10,13,3,12,9,7,0,11,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step150280 : Forces 14 118 14 [1,4,0,10,0,3,12,9,7,13,11,6,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step112647 : Forces 14 118 13 [1,4,0,10,0,3,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step150277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150278⟩, True.intro⟩, step150279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112648 : Forces 14 118 13 [1,4,0,10,0,3,0,9,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step65875 : Forces 14 118 12 [1,4,0,10,0,3,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step112644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112645⟩, True.intro⟩, step112646⟩, True.intro⟩, step112647⟩, True.intro⟩, True.intro⟩, step112648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34511 : Forces 14 118 11 [1,4,0,10,0,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step65870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65871⟩, True.intro⟩, step65872⟩, True.intro⟩, step65873⟩, True.intro⟩, True.intro⟩, step65874⟩, step65875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34512 : Forces 14 118 11 [1,4,0,0,10,3,0,9,7,0,0,6,2] [] Required := by
  refine priced 9997 [(60,p 0x6db35491aa41528e612729334618830c2),(119,p 0x6db35491aa41528e612729134618830c2),(416,p 0x6db35491aa41528e612728f34618830c2),(119,p 0x6db354916a41324e612728f34618830c2),(476,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34513 : Forces 14 118 11 [1,4,0,0,0,3,10,9,7,0,0,6,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34514 : Forces 14 118 11 [1,4,0,0,0,3,0,9,7,10,0,6,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34515 : Forces 14 118 11 [1,4,0,0,0,3,0,9,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step18352 : Forces 14 118 10 [1,4,0,0,0,3,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step34509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34510⟩, step34511⟩, step34512⟩, True.intro⟩, step34513⟩, True.intro⟩, True.intro⟩, step34514⟩, step34515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34516 : Forces 14 118 11 [1,4,0,0,0,3,0,0,7,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step65876 : Forces 14 118 12 [1,4,10,0,0,3,0,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step65877 : Forces 14 118 12 [1,4,10,11,0,3,0,0,7,9,0,6,2] [] Required := by
  refine priced 10000 [(519,p 0x366ad435692ea9473111ca40c51862883142),(130,p 0x6cd5a86ad255324e61e3148),(390,p 0x6cd5a85ad255324e61e3148),(130,p 0x6cd5a85ad255120e61e3148)] ?_
  decide +kernel

theorem step65878 : Forces 14 118 12 [1,4,10,0,11,3,0,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step65879 : Forces 14 118 12 [1,4,10,0,0,3,11,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step65880 : Forces 14 118 12 [1,4,10,0,0,3,0,11,7,9,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e62678c41862083102),(527,p 0x1b356a16b49324e61e68841842082102)] ?_
  decide +kernel

theorem step65881 : Forces 14 118 12 [1,4,10,0,0,3,0,0,7,9,11,6,2] [] Required := by
  refine priced 10003 [(114,p 0x6d528e62678c41862083102),(113,p 0x5d528e62678c41862083102),(228,p 0x5d524e62278c41862083102),(454,p 0x55324e61e68841842082102),(227,p 0x26890730f34420c2104),(228,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step34517 : Forces 14 118 11 [1,4,10,0,0,3,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step65876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65877⟩, step65878⟩, True.intro⟩, step65879⟩, step65880⟩, True.intro⟩, True.intro⟩, step65881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34518 : Forces 14 118 11 [1,4,0,10,0,3,0,0,7,9,0,6,2] [] Required := by
  refine priced 204 [(1,p 0x6cd5a86ad26d528e626414834618830c2),(9,p 0x6cd5a86ad25d528e622394834618830c2),(2,p 0x6cd5a86ad255324e61e394824418820c2),(4,p 0x6cd5a85ad255324e61e314824418820c2),(8,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step34519 : Forces 14 118 11 [1,4,0,0,10,3,0,0,7,9,0,6,2] [] Required := by
  refine priced 10004 [(345,p 0x6cd5a86ad26d528e612728f34618830c2),(345,p 0x6cd5a86ad25d528e612728f34618830c2),(115,p 0x6cd5a86ad255320e60e728d24418820c2),(344,p 0x365ad444f1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step65882 : Forces 14 118 12 [1,4,0,0,0,3,10,0,7,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step65883 : Forces 14 118 12 [1,4,11,0,0,3,10,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step65884 : Forces 14 118 12 [1,4,0,11,0,3,10,0,7,9,0,6,2] [] Required := by
  refine priced 10002 [(465,p 0x366ad435692e520e290622394834618830c2),(233,p 0x366ad435692a4a0e25061e39482c418820c2),(465,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step65885 : Forces 14 118 12 [1,4,0,0,11,3,10,0,7,9,0,6,2] [] Required := by
  refine priced 10001 [(598,p 0x366ad435692e520e290612828f34618830c2),(257,p 0x366ad435692a520e250610828f24418820c2),(42,p 0x6cb5a899083891c318818c2),(385,p 0x1b2d6a1084091c318818c2)] ?_
  decide +kernel

theorem step65886 : Forces 14 118 12 [1,4,0,0,0,3,10,11,7,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step65887 : Forces 14 118 12 [1,4,0,0,0,3,10,0,7,9,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0x54941c420c3cf24418820c2),(1429,p 0x4c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step34520 : Forces 14 118 11 [1,4,0,0,0,3,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step65882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65883⟩, step65884⟩, step65885⟩, True.intro⟩, True.intro⟩, step65886⟩, True.intro⟩, True.intro⟩, step65887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34521 : Forces 14 118 11 [1,4,0,0,0,3,0,10,7,9,0,6,2] [] Required := by
  refine priced 9998 [(567,p 0x6cd5a86ad235682a51cc4cf34618830c2),(103,p 0x6cd5a86ad22d682a49cc3cd24418820c2),(206,p 0x366ad42d692a49cc3cd24418820c2),(103,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step34522 : Forces 14 118 11 [1,4,0,0,0,3,0,0,7,9,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step18353 : Forces 14 118 10 [1,4,0,0,0,3,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step34516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34517⟩, step34518⟩, step34519⟩, True.intro⟩, step34520⟩, step34521⟩, True.intro⟩, True.intro⟩, step34522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34523 : Forces 14 118 11 [1,4,0,0,0,3,0,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34524 : Forces 14 118 11 [1,4,10,0,0,3,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step65888 : Forces 14 118 12 [1,4,0,10,0,3,0,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65889 : Forces 14 118 12 [1,4,11,10,0,3,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65890 : Forces 14 118 12 [1,4,0,10,11,3,0,0,7,0,9,6,2] [] Required := by
  refine priced 98 [(1,p 0x1b354936a94730939441c834618830c2),(3,p 0x1b35492ea92730939441c834618830c2),(3,p 0x1b35492ea92730939439c834618830c2),(2,p 0x1b35492a992730739439c82c418820c2)] ?_
  decide +kernel

theorem step112649 : Forces 14 118 13 [1,4,0,10,0,3,11,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112650 : Forces 14 118 13 [1,4,12,10,0,3,11,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112651 : Forces 14 118 13 [1,4,0,10,12,3,11,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step150281 : Forces 14 118 14 [1,4,0,10,0,3,11,12,7,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150282 : Forces 14 118 14 [1,4,13,10,0,3,11,12,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150283 : Forces 14 118 14 [1,4,0,10,13,3,11,12,7,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step150284 : Forces 14 118 14 [1,4,0,10,0,3,11,12,7,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step112652 : Forces 14 118 13 [1,4,0,10,0,3,11,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step150281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150282⟩, True.intro⟩, step150283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112653 : Forces 14 118 13 [1,4,0,10,0,3,11,0,7,12,9,6,2] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e250622394824418820c2),(555,p 0x2a4a0e21061e394824418820c2),(556,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step65891 : Forces 14 118 12 [1,4,0,10,0,3,11,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step112649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112650⟩, True.intro⟩, step112651⟩, True.intro⟩, True.intro⟩, step112652⟩, True.intro⟩, step112653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112654 : Forces 14 118 13 [1,4,0,10,0,3,0,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112655 : Forces 14 118 13 [1,4,12,10,0,3,0,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112656 : Forces 14 118 13 [1,4,0,10,12,3,0,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112657 : Forces 14 118 13 [1,4,0,10,0,3,12,11,7,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112658 : Forces 14 118 13 [1,4,0,10,0,3,0,11,7,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65892 : Forces 14 118 12 [1,4,0,10,0,3,0,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step112654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112655⟩, True.intro⟩, step112656⟩, True.intro⟩, step112657⟩, True.intro⟩, True.intro⟩, step112658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65893 : Forces 14 118 12 [1,4,0,10,0,3,0,0,7,11,9,6,2] [] Required := by
  refine priced 10003 [(114,p 0x6d528e626394834618830c2),(113,p 0x5d528e626394834618830c2),(228,p 0x5d524e622394834618830c2),(454,p 0x55324e61e314824418820c2),(227,p 0x4d120e61e314824418818c2),(228,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step34525 : Forces 14 118 11 [1,4,0,10,0,3,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step65888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65889⟩, True.intro⟩, step65890⟩, True.intro⟩, step65891⟩, step65892⟩, True.intro⟩, step65893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65894 : Forces 14 118 12 [1,4,0,0,10,3,0,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step65895 : Forces 14 118 12 [1,4,11,0,10,3,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65896 : Forces 14 118 12 [1,4,0,11,10,3,0,0,7,0,9,6,2] [] Required := by
  refine priced 98 [(1,p 0x1b354936a94730939441c834618830c2),(3,p 0x1b35492ea92730939441c834618830c2),(3,p 0x1b35492ea92730939439c834618830c2),(2,p 0x1b35492a992730739439c82c418820c2)] ?_
  decide +kernel

theorem step65897 : Forces 14 118 12 [1,4,0,0,10,3,11,0,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step65898 : Forces 14 118 12 [1,4,0,0,10,3,0,11,7,0,9,6,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0xa52878e73091c318818c2)] ?_
  decide +kernel

theorem step65899 : Forces 14 118 12 [1,4,0,0,10,3,0,0,7,11,9,6,2] [] Required := by
  refine priced 10002 [(364,p 0x5d324e610728f34618830c2),(1091,p 0x55120e60e728d24318818c2),(181,p 0x4d120e60e728d24318818c2),(182,p 0x2278e73091c318818c2)] ?_
  decide +kernel

theorem step34526 : Forces 14 118 11 [1,4,0,0,10,3,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step65894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65895⟩, step65896⟩, True.intro⟩, True.intro⟩, step65897⟩, step65898⟩, True.intro⟩, step65899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65900 : Forces 14 118 12 [1,4,0,0,0,3,10,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step65901 : Forces 14 118 12 [1,4,11,0,0,3,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step112659 : Forces 14 118 13 [1,4,0,11,0,3,10,0,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112660 : Forces 14 118 13 [1,4,12,11,0,3,10,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112661 : Forces 14 118 13 [1,4,0,11,12,3,10,0,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step168058 : Forces 14 118 15 [1,4,0,11,0,3,10,12,7,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168059 : Forces 14 118 15 [1,4,14,11,0,3,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step168060 : Forces 14 118 15 [1,4,0,11,14,3,10,12,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step168061 : Forces 14 118 15 [1,4,0,11,0,3,10,12,7,14,9,6,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step150285 : Forces 14 118 14 [1,4,0,11,0,3,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step168058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168059⟩, True.intro⟩, step168060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112662 : Forces 14 118 13 [1,4,0,11,0,3,10,12,7,0,9,6,2] [] Required := by
  refine advance 5 7 ?_ step150285
  decide +kernel

theorem step112663 : Forces 14 118 13 [1,4,0,11,0,3,10,0,7,12,9,6,2] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e250622394824418820c2),(555,p 0x2a4a0e21061e394824418820c2),(556,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step65902 : Forces 14 118 12 [1,4,0,11,0,3,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step112659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112660⟩, True.intro⟩, step112661⟩, True.intro⟩, True.intro⟩, step112662⟩, True.intro⟩, step112663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65903 : Forces 14 118 12 [1,4,0,0,11,3,10,0,7,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step65904 : Forces 14 118 12 [1,4,0,0,0,3,10,11,7,0,9,6,2] [] Required := by
  refine priced 9999 [(1000,p 0x6cb524529044f24418820c2),(333,p 0x6cb52452903cd24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step65905 : Forces 14 118 12 [1,4,0,0,0,3,10,0,7,11,9,6,2] [] Required := by
  refine priced 10000 [(714,p 0x54941c420c3cf24418820c2),(1429,p 0x4c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step34527 : Forces 14 118 11 [1,4,0,0,0,3,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step65900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65901⟩, step65902⟩, step65903⟩, True.intro⟩, True.intro⟩, step65904⟩, True.intro⟩, step65905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34528 : Forces 14 118 11 [1,4,0,0,0,3,0,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step34529 : Forces 14 118 11 [1,4,0,0,0,3,0,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step18354 : Forces 14 118 10 [1,4,0,0,0,3,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step34523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34524⟩, step34525⟩, step34526⟩, True.intro⟩, step34527⟩, step34528⟩, True.intro⟩, step34529⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
