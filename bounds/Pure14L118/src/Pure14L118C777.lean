import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10828 : Forces 14 118 9 [1,0,0,4,0,7,0,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37799 : Forces 14 118 11 [1,8,0,4,0,7,0,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step37800 : Forces 14 118 11 [1,8,10,4,0,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db35492aa92730f1ca40c51852882942),(833,p 0x1b6ca524aa641cc3462902946),(417,p 0xdaa52924d120e61a3148)] ?_
  decide +kernel

theorem step37801 : Forces 14 118 11 [1,8,0,4,10,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 98 [(4,p 0x6db354936a92730939441c834618830c2),(5,p 0x6db35492a992730839439c834518828c2),(1,p 0x1b294a2239ce),(1,p 0x316b2239ce)] ?_
  decide +kernel

theorem step71244 : Forces 14 118 12 [1,8,0,4,0,7,10,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step71245 : Forces 14 118 12 [1,8,11,4,0,7,10,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa495290712830f1ca40c51852882942),(666,p 0x36a94a49325071a2948),(667,p 0x36a94a4932107162948)] ?_
  decide +kernel

theorem step71246 : Forces 14 118 12 [1,8,0,4,11,7,10,0,6,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa49729071283094144a083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step71247 : Forces 14 118 12 [1,8,0,4,0,7,10,11,6,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step71248 : Forces 14 118 12 [1,8,0,4,0,7,10,0,6,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step117971 : Forces 14 118 13 [1,8,0,4,0,7,10,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117972 : Forces 14 118 13 [1,8,12,4,0,7,10,0,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117973 : Forces 14 118 13 [1,8,0,4,12,7,10,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152626 : Forces 14 118 14 [1,8,0,4,0,7,10,12,6,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152627 : Forces 14 118 14 [1,8,13,4,0,7,10,12,6,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step152628 : Forces 14 118 14 [1,8,0,4,13,7,10,12,6,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152629 : Forces 14 118 14 [1,8,0,4,0,7,10,12,6,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step117974 : Forces 14 118 13 [1,8,0,4,0,7,10,12,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step152626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152627⟩, True.intro⟩, step152628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117975 : Forces 14 118 13 [1,8,0,4,0,7,10,0,6,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71249 : Forces 14 118 12 [1,8,0,4,0,7,10,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step117971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117972⟩, True.intro⟩, step117973⟩, True.intro⟩, True.intro⟩, step117974⟩, True.intro⟩, step117975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37802 : Forces 14 118 11 [1,8,0,4,0,7,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71245⟩, True.intro⟩, step71246⟩, True.intro⟩, True.intro⟩, step71247⟩, True.intro⟩, step71248⟩, step71249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71250 : Forces 14 118 12 [1,8,0,4,0,7,0,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71251 : Forces 14 118 12 [1,8,11,4,0,7,0,10,6,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71252 : Forces 14 118 12 [1,8,0,4,11,7,0,10,6,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step117976 : Forces 14 118 13 [1,8,0,4,0,7,11,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117977 : Forces 14 118 13 [1,8,12,4,0,7,11,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step117978 : Forces 14 118 13 [1,8,0,4,12,7,11,10,6,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step117979 : Forces 14 118 13 [1,8,0,4,0,7,11,10,6,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step152630 : Forces 14 118 14 [1,8,0,4,0,7,11,10,6,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152631 : Forces 14 118 14 [1,8,13,4,0,7,11,10,6,0,12,3,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step152632 : Forces 14 118 14 [1,8,0,4,13,7,11,10,6,0,12,3,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step152633 : Forces 14 118 14 [1,8,0,4,0,7,11,10,6,13,12,3,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step117980 : Forces 14 118 13 [1,8,0,4,0,7,11,10,6,0,12,3,2] [] Required := by
  refine splitGap ?_ step152630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152631⟩, True.intro⟩, step152632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71253 : Forces 14 118 12 [1,8,0,4,0,7,11,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117977⟩, True.intro⟩, step117978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117979⟩, step117980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71254 : Forces 14 118 12 [1,8,0,4,0,7,0,10,6,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step71255 : Forces 14 118 12 [1,8,0,4,0,7,0,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37803 : Forces 14 118 11 [1,8,0,4,0,7,0,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71251⟩, True.intro⟩, step71252⟩, True.intro⟩, step71253⟩, True.intro⟩, True.intro⟩, step71254⟩, step71255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37804 : Forces 14 118 11 [1,8,0,4,0,7,0,0,6,10,0,3,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a86ad26d528e622414834618830c2),(445,p 0x6cd5a86ad255524e61e394834518828c2),(222,p 0x6cd5a86ad255524e61e39482c418820c2),(222,p 0x366ad455320e61a314824418820c2),(222,p 0x2239ce)] ?_
  decide +kernel

theorem step71256 : Forces 14 118 12 [1,8,0,4,0,7,0,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step71257 : Forces 14 118 12 [1,8,11,4,0,7,0,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step71258 : Forces 14 118 12 [1,8,0,4,11,7,0,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step117981 : Forces 14 118 13 [1,8,0,4,0,7,11,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117982 : Forces 14 118 13 [1,8,12,4,0,7,11,0,6,0,10,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa495250712830f1ca40a51852882942),(454,p 0x366a9254941c4a0c3c72902946),(909,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step117983 : Forces 14 118 13 [1,8,0,4,12,7,11,0,6,0,10,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a928389418420a34518828c2),(1,p 0xa5284210),(1,p 0x4210)] ?_
  decide +kernel

theorem step117984 : Forces 14 118 13 [1,8,0,4,0,7,11,12,6,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step117985 : Forces 14 118 13 [1,8,0,4,0,7,11,0,6,12,10,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step71259 : Forces 14 118 12 [1,8,0,4,0,7,11,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step117981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117982⟩, True.intro⟩, step117983⟩, True.intro⟩, True.intro⟩, step117984⟩, True.intro⟩, step117985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117986 : Forces 14 118 13 [1,8,0,4,0,7,0,11,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step117987 : Forces 14 118 13 [1,8,12,4,0,7,0,11,6,0,10,3,2] [] Required := by
  refine priced 9998 [(1034,p 0x36629229482649cc3c62903146),(345,p 0xb94a49320e61a3148),(345,p 0xa94a4911ce61a3148)] ?_
  decide +kernel

theorem step117988 : Forces 14 118 13 [1,8,0,4,12,7,0,11,6,0,10,3,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step169629 : Forces 14 118 15 [1,8,0,4,0,7,12,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169630 : Forces 14 118 15 [1,8,14,4,0,7,12,11,6,0,10,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step169631 : Forces 14 118 15 [1,8,0,4,14,7,12,11,6,0,10,3,2] [] Required := by
  refine priced 13 [(1,p 0xd9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step169632 : Forces 14 118 15 [1,8,0,4,0,7,12,11,6,14,10,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step152634 : Forces 14 118 14 [1,8,0,4,0,7,12,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step169629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169630⟩, True.intro⟩, step169631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117989 : Forces 14 118 13 [1,8,0,4,0,7,12,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152634
  decide +kernel

theorem step117990 : Forces 14 118 13 [1,8,0,4,0,7,0,11,6,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step71260 : Forces 14 118 12 [1,8,0,4,0,7,0,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step117986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117987⟩, True.intro⟩, step117988⟩, True.intro⟩, step117989⟩, True.intro⟩, True.intro⟩, step117990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71261 : Forces 14 118 12 [1,8,0,4,0,7,0,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step37805 : Forces 14 118 11 [1,8,0,4,0,7,0,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step71256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71257⟩, True.intro⟩, step71258⟩, True.intro⟩, step71259⟩, step71260⟩, True.intro⟩, step71261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20370 : Forces 14 118 10 [1,8,0,4,0,7,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step37799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37800⟩, True.intro⟩, step37801⟩, True.intro⟩, step37802⟩, step37803⟩, True.intro⟩, step37804⟩, step37805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10829 : Forces 14 118 9 [1,8,0,4,0,7,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20370
  decide +kernel

theorem step10830 : Forces 14 118 9 [1,0,8,4,0,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0xdb66a925d524e622394818a3162882),(208,p 0xdb65a9255324e61e314814a3122082),(209,p 0x6d7294926990730d14a4122082),(208,p 0x6d729492688e730d14a4122082),(208,p 0x6d529492688e730d14a4122082)] ?_
  decide +kernel

theorem step10831 : Forces 14 118 9 [1,0,0,4,8,7,0,0,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a925d524e61072873906962882),(217,p 0xd94a51344739838e1882)] ?_
  decide +kernel

theorem step10832 : Forces 14 118 9 [1,0,0,4,0,7,8,0,6,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step20371 : Forces 14 118 10 [1,0,0,4,0,7,0,8,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc4472906962882),(2,p 0xdb6529229482641cc3c62904922082),(2,p 0x6ca52888e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step71262 : Forces 14 118 12 [1,9,0,4,0,7,0,8,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step71263 : Forces 14 118 12 [1,9,11,4,0,7,0,8,6,0,0,3,2] [] Required := by
  refine priced 10003 [(93,p 0x36d9aa48b520a94731320a40e51862883142),(185,p 0xdb6529229482649cc3c62902946),(1111,p 0xdb6529229482641cc3462902946),(185,p 0xdae529229482641cc3462902946),(185,p 0x6d529492641cc3462902946)] ?_
  decide +kernel

theorem step71264 : Forces 14 118 12 [1,9,0,4,11,7,0,8,6,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step71265 : Forces 14 118 12 [1,9,0,4,0,7,11,8,6,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x36d9aa48d520528e29462649483c618830c2),(263,p 0xdb6529229481e31482c418820c2),(790,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step71266 : Forces 14 118 12 [1,9,0,4,0,7,0,8,6,11,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad435691ab41528e622414834618830c2),(527,p 0x1b356a16b49324e61a31482c418820c2)] ?_
  decide +kernel

theorem step71267 : Forces 14 118 12 [1,9,0,4,0,7,0,8,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step37806 : Forces 14 118 11 [1,9,0,4,0,7,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71263⟩, True.intro⟩, step71264⟩, True.intro⟩, step71265⟩, True.intro⟩, True.intro⟩, step71266⟩, step71267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20372 : Forces 14 118 10 [1,9,0,4,0,7,0,8,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step37806
  decide +kernel

theorem step20373 : Forces 14 118 10 [1,0,9,4,0,7,0,8,6,0,0,3,2] [] Required := by
  refine priced 10001 [(476,p 0x6db354916a41524e622394818a3162882),(476,p 0x6db294914a41320e61a314814a3122082),(477,p 0x36c94a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step20374 : Forces 14 118 10 [1,0,0,4,9,7,0,8,6,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6db354916a41524e61072873906962882),(217,p 0x36529444739838e1882)] ?_
  decide +kernel

theorem step20375 : Forces 14 118 10 [1,0,0,4,0,7,9,8,6,0,0,3,2] [] Required := by
  refine priced 10000 [(263,p 0x6db35491aa40a51c528c4c929089a3082),(1053,p 0x1b6ca52452903c62904922082)] ?_
  decide +kernel

theorem step20376 : Forces 14 118 10 [1,0,0,4,0,7,0,8,6,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x6cd5a86ad231682a49cc4482906962882),(416,p 0x366ad431692649cc3c72905922082),(417,p 0x1b316a2641cc3462905922082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step20377 : Forces 14 118 10 [1,0,0,4,0,7,0,8,6,0,9,3,2] [] Required := by
  refine collision 7 9 10 13 14 ?_
  decide +kernel

theorem step10833 : Forces 14 118 9 [1,0,0,4,0,7,0,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step20371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20372⟩, step20373⟩, True.intro⟩, step20374⟩, True.intro⟩, step20375⟩, True.intro⟩, True.intro⟩, step20376⟩, step20377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10834 : Forces 14 118 9 [1,0,0,4,0,7,0,0,6,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0x6cd5a8aa641cc3c62904922082)] ?_
  decide +kernel

theorem step10835 : Forces 14 118 9 [1,0,0,4,0,7,0,0,6,0,8,3,2] [] Required := by
  refine priced 10006 [(132,p 0x6cd524daa49cc4c829079a3082),(263,p 0x6cd524aa649cc3c72906962882),(658,p 0x6cd524aa649cc3c72906922082),(394,p 0x4c739c38a1082),(527,p 0x111ce70a1082),(394,p 0x21080a1082)] ?_
  decide +kernel

theorem step4631 : Forces 14 118 8 [1,0,0,4,0,7,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step10828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10829⟩, step10830⟩, True.intro⟩, step10831⟩, True.intro⟩, step10832⟩, step10833⟩, True.intro⟩, step10834⟩, step10835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10836 : Forces 14 118 9 [1,0,0,4,0,0,7,0,6,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b9483934472906962882),(2,p 0x1b6ca524a9283913c62904922082),(2,p 0x1b294a26420e3c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step37807 : Forces 14 118 11 [1,8,0,4,0,0,7,0,6,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37808 : Forces 14 118 11 [1,8,10,4,0,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step37809 : Forces 14 118 11 [1,8,0,4,10,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e4c8314398834518828c2),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step71268 : Forces 14 118 12 [1,8,0,4,0,10,7,0,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step71269 : Forces 14 118 12 [1,8,11,4,0,10,7,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x36d9aa495290712830f1ca40c51852882942),(666,p 0x36a94a49325071a2948),(667,p 0x36a94a4932107162948)] ?_
  decide +kernel

theorem step71270 : Forces 14 118 12 [1,8,0,4,11,10,7,0,6,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x36d9aa49729071283094144a083c618830c2),(2,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step71271 : Forces 14 118 12 [1,8,0,4,0,10,7,11,6,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step71272 : Forces 14 118 12 [1,8,0,4,0,10,7,0,6,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step117991 : Forces 14 118 13 [1,8,0,4,0,10,7,0,6,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step117992 : Forces 14 118 13 [1,8,12,4,0,10,7,0,6,0,11,3,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step117993 : Forces 14 118 13 [1,8,0,4,12,10,7,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step152635 : Forces 14 118 14 [1,8,0,4,0,10,7,12,6,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step152636 : Forces 14 118 14 [1,8,13,4,0,10,7,12,6,0,11,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step152637 : Forces 14 118 14 [1,8,0,4,13,10,7,12,6,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step152638 : Forces 14 118 14 [1,8,0,4,0,10,7,12,6,13,11,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step117994 : Forces 14 118 13 [1,8,0,4,0,10,7,12,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step152635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152636⟩, True.intro⟩, step152637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117995 : Forces 14 118 13 [1,8,0,4,0,10,7,0,6,12,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step71273 : Forces 14 118 12 [1,8,0,4,0,10,7,0,6,0,11,3,2] [] Required := by
  refine splitGap ?_ step117991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117992⟩, True.intro⟩, step117993⟩, True.intro⟩, True.intro⟩, step117994⟩, True.intro⟩, step117995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37810 : Forces 14 118 11 [1,8,0,4,0,10,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71269⟩, True.intro⟩, step71270⟩, True.intro⟩, True.intro⟩, step71271⟩, True.intro⟩, step71272⟩, step71273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71274 : Forces 14 118 12 [1,8,0,4,0,0,7,10,6,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step71275 : Forces 14 118 12 [1,8,11,4,0,0,7,10,6,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step71276 : Forces 14 118 12 [1,8,0,4,11,0,7,10,6,0,0,3,2] [] Required := by
  refine priced 10002 [(157,p 0x36d9aa48c520528e4c9314418834518828c2),(709,p 0x36d9aa48b520528e4c8314398834518828c2),(158,p 0xdaa529244631431882c418820c2),(236,p 0x1ab58631818c6)] ?_
  decide +kernel

theorem step117996 : Forces 14 118 13 [1,8,0,4,0,11,7,10,6,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step117997 : Forces 14 118 13 [1,8,12,4,0,11,7,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step117998 : Forces 14 118 13 [1,8,0,4,12,11,7,10,6,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step117999 : Forces 14 118 13 [1,8,0,4,0,11,7,10,6,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step118000 : Forces 14 118 13 [1,8,0,4,0,11,7,10,6,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71277 : Forces 14 118 12 [1,8,0,4,0,11,7,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step117996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117997⟩, True.intro⟩, step117998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117999⟩, step118000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71278 : Forces 14 118 12 [1,8,0,4,0,0,7,10,6,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step71279 : Forces 14 118 12 [1,8,0,4,0,0,7,10,6,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step37811 : Forces 14 118 11 [1,8,0,4,0,0,7,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step71274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71275⟩, True.intro⟩, step71276⟩, step71277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71278⟩, step71279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37812 : Forces 14 118 11 [1,8,0,4,0,0,7,0,6,10,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x6cd5a86ad25ca41c9a2394834518828c2),(257,p 0x6cd5a86ad254a41c99e31482c418820c2),(256,p 0x10840631818c6)] ?_
  decide +kernel

theorem step71280 : Forces 14 118 12 [1,8,0,4,0,0,7,0,6,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step71281 : Forces 14 118 12 [1,8,11,4,0,0,7,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 10 13 15 ?_
  decide +kernel

theorem step71282 : Forces 14 118 12 [1,8,0,4,11,0,7,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step118001 : Forces 14 118 13 [1,8,0,4,0,11,7,0,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step118002 : Forces 14 118 13 [1,8,12,4,0,11,7,0,6,0,10,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa495250712830f1ca40a51852882942),(454,p 0x366a9254941c4a0c3c72902946),(909,p 0xa94a49325071a2948)] ?_
  decide +kernel

theorem step118003 : Forces 14 118 13 [1,8,0,4,12,11,7,0,6,0,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd524b948389418420a34518828c2),(1,p 0x6cd524a928389418420a34518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step118004 : Forces 14 118 13 [1,8,0,4,0,11,7,12,6,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step118005 : Forces 14 118 13 [1,8,0,4,0,11,7,0,6,12,10,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step71283 : Forces 14 118 12 [1,8,0,4,0,11,7,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step118001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118002⟩, True.intro⟩, step118003⟩, True.intro⟩, True.intro⟩, step118004⟩, True.intro⟩, step118005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118006 : Forces 14 118 13 [1,8,0,4,0,0,7,11,6,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step118007 : Forces 14 118 13 [1,8,12,4,0,0,7,11,6,0,10,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step118008 : Forces 14 118 13 [1,8,0,4,12,0,7,11,6,0,10,3,2] [] Required := by
  refine priced 11 [(1,p 0xd9aa48a520528e4c831439882c518828c2),(1,p 0x14a50731820c6)] ?_
  decide +kernel

theorem step169633 : Forces 14 118 15 [1,8,0,4,0,12,7,11,6,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step169634 : Forces 14 118 15 [1,8,14,4,0,12,7,11,6,0,10,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step169635 : Forces 14 118 15 [1,8,0,4,14,12,7,11,6,0,10,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step169636 : Forces 14 118 15 [1,8,0,4,0,12,7,11,6,14,10,3,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step152639 : Forces 14 118 14 [1,8,0,4,0,12,7,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step169633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169634⟩, True.intro⟩, step169635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118009 : Forces 14 118 13 [1,8,0,4,0,12,7,11,6,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152639
  decide +kernel

theorem step118010 : Forces 14 118 13 [1,8,0,4,0,0,7,11,6,12,10,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step71284 : Forces 14 118 12 [1,8,0,4,0,0,7,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step118006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118007⟩, True.intro⟩, step118008⟩, step118009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71285 : Forces 14 118 12 [1,8,0,4,0,0,7,0,6,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37813 : Forces 14 118 11 [1,8,0,4,0,0,7,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step71280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71281⟩, True.intro⟩, step71282⟩, step71283⟩, True.intro⟩, step71284⟩, True.intro⟩, step71285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20378 : Forces 14 118 10 [1,8,0,4,0,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step37807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37808⟩, True.intro⟩, step37809⟩, step37810⟩, True.intro⟩, step37811⟩, True.intro⟩, step37812⟩, step37813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10837 : Forces 14 118 9 [1,8,0,4,0,0,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20378
  decide +kernel

theorem step10838 : Forces 14 118 9 [1,0,8,4,0,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 9998 [(158,p 0xdb66a925ca41c9a239481ca3162882),(237,p 0xdb66a925ca41c9a2394818a3162882),(158,p 0xdb66a9254a41c99e394818a3162882),(119,p 0xdb66a9254941c99e314814a3122082),(257,p 0xdb6529254941c99e314814a3122082),(118,p 0xdb652924c941c89e314814a3122082),(257,p 0x6d52949264a0e3cd14a4122082),(178,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step10839 : Forces 14 118 9 [1,0,0,4,8,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 10002 [(886,p 0xdb66a925ca41c99062873106962882),(127,p 0xdaa52924c941c88e62873105922082),(253,p 0x356b10840631838a1082)] ?_
  decide +kernel

theorem step10840 : Forces 14 118 9 [1,0,0,4,0,8,7,0,6,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb65a9254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step10841 : Forces 14 118 9 [1,0,0,4,0,0,7,8,6,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step10842 : Forces 14 118 9 [1,0,0,4,0,0,7,0,6,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4b9483934472906962882),(1,p 0x6cd5a8a9283913c62904922082)] ?_
  decide +kernel

theorem step10843 : Forces 14 118 9 [1,0,0,4,0,0,7,0,6,0,8,3,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd524a9283933c72905962882),(555,p 0x6cc524a9283933c72905922082),(556,p 0xa528992838f2c529048a1082)] ?_
  decide +kernel

theorem step4632 : Forces 14 118 8 [1,0,0,4,0,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step10836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10837⟩, step10838⟩, True.intro⟩, step10839⟩, step10840⟩, True.intro⟩, step10841⟩, True.intro⟩, step10842⟩, step10843⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
