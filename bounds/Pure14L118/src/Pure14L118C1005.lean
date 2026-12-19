import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42331 : Forces 14 118 11 [3,1,0,0,0,6,9,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step42332 : Forces 14 118 11 [3,1,10,0,0,6,9,0,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step80878 : Forces 14 118 12 [3,1,0,10,0,6,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80879 : Forces 14 118 12 [3,1,11,10,0,6,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step80880 : Forces 14 118 12 [3,1,0,10,11,6,9,0,8,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x36d9aa4952907128309414420834618830c2),(2,p 0x1b6cd524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step128972 : Forces 14 118 13 [3,1,0,10,0,6,9,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128973 : Forces 14 118 13 [3,1,12,10,0,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step128974 : Forces 14 118 13 [3,1,0,10,12,6,9,11,8,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step128975 : Forces 14 118 13 [3,1,0,10,0,6,9,11,8,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step128976 : Forces 14 118 13 [3,1,0,10,0,6,9,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step80881 : Forces 14 118 12 [3,1,0,10,0,6,9,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128973⟩, True.intro⟩, step128974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128975⟩, step128976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128977 : Forces 14 118 13 [3,1,0,10,0,6,9,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128978 : Forces 14 118 13 [3,1,12,10,0,6,9,0,8,11,0,5,2] [] Required := by
  refine priced 10002 [(357,p 0x1b356a1ab49529071483111ca40c51862883142),(357,p 0x366ad42d692a4a0e21061e3148),(715,p 0x1b356a2a4a0e21061e3148)] ?_
  decide +kernel

theorem step128979 : Forces 14 118 13 [3,1,0,10,12,6,9,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128980 : Forces 14 118 13 [3,1,0,10,0,6,9,12,8,11,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128981 : Forces 14 118 13 [3,1,0,10,0,6,9,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80882 : Forces 14 118 12 [3,1,0,10,0,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step128977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128978⟩, True.intro⟩, step128979⟩, True.intro⟩, True.intro⟩, step128980⟩, True.intro⟩, True.intro⟩, step128981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128982 : Forces 14 118 13 [3,1,0,10,0,6,9,0,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128983 : Forces 14 118 13 [3,1,12,10,0,6,9,0,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step128984 : Forces 14 118 13 [3,1,0,10,12,6,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step158661 : Forces 14 118 14 [3,1,0,10,0,6,9,12,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158662 : Forces 14 118 14 [3,1,13,10,0,6,9,12,8,0,11,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step158663 : Forces 14 118 14 [3,1,0,10,13,6,9,12,8,0,11,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step158664 : Forces 14 118 14 [3,1,0,10,0,6,9,12,8,13,11,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step128985 : Forces 14 118 13 [3,1,0,10,0,6,9,12,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step158661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158662⟩, True.intro⟩, step158663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128986 : Forces 14 118 13 [3,1,0,10,0,6,9,0,8,12,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80883 : Forces 14 118 12 [3,1,0,10,0,6,9,0,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step128982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128983⟩, True.intro⟩, step128984⟩, True.intro⟩, True.intro⟩, step128985⟩, True.intro⟩, step128986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42333 : Forces 14 118 11 [3,1,0,10,0,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80879⟩, True.intro⟩, step80880⟩, True.intro⟩, True.intro⟩, step80881⟩, True.intro⟩, step80882⟩, step80883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80884 : Forces 14 118 12 [3,1,0,0,10,6,9,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step80885 : Forces 14 118 12 [3,1,11,0,10,6,9,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step80886 : Forces 14 118 12 [3,1,0,11,10,6,9,0,8,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x36d9aa4952907128309414420834618830c2),(2,p 0x1b6cd524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step80887 : Forces 14 118 12 [3,1,0,0,10,6,9,11,8,0,0,5,2] [] Required := by
  refine priced 10004 [(179,p 0x1b6cd5246290294714a3113c718830c2),(178,p 0x1b6cd5246290294714a31134618830c2),(179,p 0x1b6cd5245a90294714a31134618830c2),(1071,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step128987 : Forces 14 118 13 [3,1,0,0,10,6,9,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128988 : Forces 14 118 13 [3,1,12,0,10,6,9,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step128989 : Forces 14 118 13 [3,1,0,12,10,6,9,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128990 : Forces 14 118 13 [3,1,0,0,10,6,9,12,8,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step128991 : Forces 14 118 13 [3,1,0,0,10,6,9,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80888 : Forces 14 118 12 [3,1,0,0,10,6,9,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step128987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128988⟩, step128989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128990⟩, True.intro⟩, True.intro⟩, step128991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80889 : Forces 14 118 12 [3,1,0,0,10,6,9,0,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step42334 : Forces 14 118 11 [3,1,0,0,10,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80885⟩, step80886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80887⟩, True.intro⟩, step80888⟩, step80889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80890 : Forces 14 118 12 [3,1,0,0,0,6,9,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step80891 : Forces 14 118 12 [3,1,11,0,0,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step128992 : Forces 14 118 13 [3,1,0,11,0,6,9,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128993 : Forces 14 118 13 [3,1,12,11,0,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step128994 : Forces 14 118 13 [3,1,0,11,12,6,9,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step128995 : Forces 14 118 13 [3,1,0,11,0,6,9,10,8,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128996 : Forces 14 118 13 [3,1,0,11,0,6,9,10,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80892 : Forces 14 118 12 [3,1,0,11,0,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128993⟩, True.intro⟩, step128994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128995⟩, step128996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80893 : Forces 14 118 12 [3,1,0,0,11,6,9,10,8,0,0,5,2] [] Required := by
  refine priced 10004 [(179,p 0x1b6cd5246290294714a3113c718830c2),(178,p 0x1b6cd5246290294714a31134618830c2),(179,p 0x1b6cd5245a90294714a31134618830c2),(1071,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step80894 : Forces 14 118 12 [3,1,0,0,0,6,9,10,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80895 : Forces 14 118 12 [3,1,0,0,0,6,9,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42335 : Forces 14 118 11 [3,1,0,0,0,6,9,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80891⟩, step80892⟩, step80893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80894⟩, step80895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80896 : Forces 14 118 12 [3,1,0,0,0,6,9,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step80897 : Forces 14 118 12 [3,1,11,0,0,6,9,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step80898 : Forces 14 118 12 [3,1,0,11,0,6,9,0,8,10,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step128997 : Forces 14 118 13 [3,1,0,0,11,6,9,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128998 : Forces 14 118 13 [3,1,12,0,11,6,9,0,8,10,0,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1b356a1ab495290712830941478c41862083102),(715,p 0x18b5884202108),(2142,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128999 : Forces 14 118 13 [3,1,0,12,11,6,9,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step129000 : Forces 14 118 13 [3,1,0,0,11,6,9,12,8,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step129001 : Forces 14 118 13 [3,1,0,0,11,6,9,0,8,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step80899 : Forces 14 118 12 [3,1,0,0,11,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step128997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128998⟩, step128999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129000⟩, True.intro⟩, True.intro⟩, step129001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80900 : Forces 14 118 12 [3,1,0,0,0,6,9,11,8,10,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step80901 : Forces 14 118 12 [3,1,0,0,0,6,9,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step42336 : Forces 14 118 11 [3,1,0,0,0,6,9,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step80896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80897⟩, step80898⟩, step80899⟩, True.intro⟩, True.intro⟩, step80900⟩, True.intro⟩, True.intro⟩, step80901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42337 : Forces 14 118 11 [3,1,0,0,0,6,9,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step22475 : Forces 14 118 10 [3,1,0,0,0,6,9,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42332⟩, step42333⟩, step42334⟩, True.intro⟩, True.intro⟩, step42335⟩, True.intro⟩, step42336⟩, step42337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42338 : Forces 14 118 11 [3,1,0,0,0,6,0,9,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42339 : Forces 14 118 11 [3,1,10,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step80902 : Forces 14 118 12 [3,1,0,10,0,6,0,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80903 : Forces 14 118 12 [3,1,11,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48b520a9473131ca40c51862883142),(2,p 0x6d7294914a41320e61a3148),(4,p 0x36b94a4911ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step80904 : Forces 14 118 12 [3,1,0,10,11,6,0,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step80905 : Forces 14 118 12 [3,1,0,10,0,6,11,9,8,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step80906 : Forces 14 118 12 [3,1,0,10,0,6,0,9,8,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step129002 : Forces 14 118 13 [3,1,0,10,0,6,0,9,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129003 : Forces 14 118 13 [3,1,12,10,0,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step129004 : Forces 14 118 13 [3,1,0,10,12,6,0,9,8,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step129005 : Forces 14 118 13 [3,1,0,10,0,6,12,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step129006 : Forces 14 118 13 [3,1,0,10,0,6,0,9,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80907 : Forces 14 118 12 [3,1,0,10,0,6,0,9,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step129002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129003⟩, True.intro⟩, step129004⟩, True.intro⟩, step129005⟩, True.intro⟩, True.intro⟩, step129006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42340 : Forces 14 118 11 [3,1,0,10,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80903⟩, True.intro⟩, step80904⟩, True.intro⟩, step80905⟩, True.intro⟩, True.intro⟩, step80906⟩, step80907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42341 : Forces 14 118 11 [3,1,0,0,10,6,0,9,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step80908 : Forces 14 118 12 [3,1,0,0,0,6,10,9,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step80909 : Forces 14 118 12 [3,1,11,0,0,6,10,9,8,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x6d529491a2108),(833,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step129007 : Forces 14 118 13 [3,1,0,11,0,6,10,9,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step129008 : Forces 14 118 13 [3,1,12,11,0,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step129009 : Forces 14 118 13 [3,1,0,11,12,6,10,9,8,0,0,5,2] [] Required := by
  refine priced 42 [(3,p 0x6db354918a40a51c528c34618830c2),(1,p 0xdae529224418820c2)] ?_
  decide +kernel

theorem step129010 : Forces 14 118 13 [3,1,0,11,0,6,10,9,8,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step129011 : Forces 14 118 13 [3,1,0,11,0,6,10,9,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step80910 : Forces 14 118 12 [3,1,0,11,0,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step129007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129008⟩, True.intro⟩, step129009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129010⟩, step129011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80911 : Forces 14 118 12 [3,1,0,0,11,6,10,9,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step80912 : Forces 14 118 12 [3,1,0,0,0,6,10,9,8,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step80913 : Forces 14 118 12 [3,1,0,0,0,6,10,9,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42342 : Forces 14 118 11 [3,1,0,0,0,6,10,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80909⟩, step80910⟩, step80911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80912⟩, step80913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42343 : Forces 14 118 11 [3,1,0,0,0,6,0,9,8,10,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42344 : Forces 14 118 11 [3,1,0,0,0,6,0,9,8,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step22476 : Forces 14 118 10 [3,1,0,0,0,6,0,9,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42339⟩, step42340⟩, step42341⟩, True.intro⟩, step42342⟩, True.intro⟩, True.intro⟩, step42343⟩, step42344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42345 : Forces 14 118 11 [3,1,0,0,0,6,0,0,8,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step42346 : Forces 14 118 11 [3,1,10,0,0,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step42347 : Forces 14 118 11 [3,1,0,10,0,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a86ad25d528e622394834618830c2),(555,p 0x6cd5a862d255324e61e314824418820c2)] ?_
  decide +kernel

theorem step42348 : Forces 14 118 11 [3,1,0,0,10,6,0,0,8,9,0,5,2] [] Required := by
  refine priced 10004 [(690,p 0x6cd5a86ad265528e612728f34618830c2),(115,p 0x6cd5a86ad255320e60e728d24418820c2),(344,p 0x1b2d6a2278e73091c318818c2)] ?_
  decide +kernel

theorem step80914 : Forces 14 118 12 [3,1,0,0,0,6,10,0,8,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step80915 : Forces 14 118 12 [3,1,11,0,0,6,10,0,8,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step80916 : Forces 14 118 12 [3,1,0,11,0,6,10,0,8,9,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0x366ad435692a520e290622394834618828c2),(312,p 0x366ad435692a520e25062239482c518828c2),(312,p 0x366ad42d692a4a0e25061e314824418820c2),(313,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80917 : Forces 14 118 12 [3,1,0,0,11,6,10,0,8,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step80918 : Forces 14 118 12 [3,1,0,0,0,6,10,11,8,9,0,5,2] [] Required := by
  refine priced 10000 [(465,p 0xd9ab50d5a45ad04cf34618828c2),(698,p 0x6cd5a85ad23cd24418820c2),(116,p 0x6ad63491c318818c2),(116,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step80919 : Forces 14 118 12 [3,1,0,0,0,6,10,0,8,9,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42349 : Forces 14 118 11 [3,1,0,0,0,6,10,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step80914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80915⟩, step80916⟩, step80917⟩, True.intro⟩, True.intro⟩, step80918⟩, True.intro⟩, True.intro⟩, step80919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42350 : Forces 14 118 11 [3,1,0,0,0,6,0,10,8,9,0,5,2] [] Required := by
  refine priced 10004 [(556,p 0x6cd5a86ad235682a51cc4cf34618830c2),(555,p 0x1b356a2641cc3cb24418820c2)] ?_
  decide +kernel

theorem step42351 : Forces 14 118 11 [3,1,0,0,0,6,0,0,8,9,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step22477 : Forces 14 118 10 [3,1,0,0,0,6,0,0,8,9,0,5,2] [] Required := by
  refine splitGap ?_ step42345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42346⟩, step42347⟩, step42348⟩, True.intro⟩, step42349⟩, step42350⟩, True.intro⟩, True.intro⟩, step42351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42352 : Forces 14 118 11 [3,1,0,0,0,6,0,0,8,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step42353 : Forces 14 118 11 [3,1,10,0,0,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step80920 : Forces 14 118 12 [3,1,0,10,0,6,0,0,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step80921 : Forces 14 118 12 [3,1,11,10,0,6,0,0,8,0,9,5,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94a493447398314a),(1428,p 0xb94a4933c7398314a),(1429,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step129012 : Forces 14 118 13 [3,1,0,10,11,6,0,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step129013 : Forces 14 118 13 [3,1,12,10,11,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158665 : Forces 14 118 14 [3,1,0,10,11,6,12,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158666 : Forces 14 118 14 [3,1,13,10,11,6,12,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158667 : Forces 14 118 14 [3,1,0,10,11,6,12,13,8,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step158668 : Forces 14 118 14 [3,1,0,10,11,6,12,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step129014 : Forces 14 118 13 [3,1,0,10,11,6,12,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158667⟩, True.intro⟩, step158668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158669 : Forces 14 118 14 [3,1,0,10,11,6,0,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158670 : Forces 14 118 14 [3,1,13,10,11,6,0,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180304 : Forces 14 118 16 [3,1,0,10,11,6,13,12,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180305 : Forces 14 118 16 [3,1,15,10,11,6,13,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180306 : Forces 14 118 16 [3,1,0,10,11,6,13,12,8,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step172664 : Forces 14 118 15 [3,1,0,10,11,6,13,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158671 : Forces 14 118 14 [3,1,0,10,11,6,13,12,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172664
  decide +kernel

theorem step158672 : Forces 14 118 14 [3,1,0,10,11,6,0,12,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step129015 : Forces 14 118 13 [3,1,0,10,11,6,0,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158671⟩, True.intro⟩, True.intro⟩, step158672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129016 : Forces 14 118 13 [3,1,0,10,11,6,0,0,8,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step80922 : Forces 14 118 12 [3,1,0,10,11,6,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129014⟩, step129015⟩, True.intro⟩, step129016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129017 : Forces 14 118 13 [3,1,0,10,0,6,11,0,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step129018 : Forces 14 118 13 [3,1,12,10,0,6,11,0,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158673 : Forces 14 118 14 [3,1,0,10,12,6,11,0,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158674 : Forces 14 118 14 [3,1,13,10,12,6,11,0,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180307 : Forces 14 118 16 [3,1,0,10,12,6,11,13,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180308 : Forces 14 118 16 [3,1,15,10,12,6,11,13,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180309 : Forces 14 118 16 [3,1,0,10,12,6,11,13,8,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step172665 : Forces 14 118 15 [3,1,0,10,12,6,11,13,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158675 : Forces 14 118 14 [3,1,0,10,12,6,11,13,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172665
  decide +kernel

theorem step158676 : Forces 14 118 14 [3,1,0,10,12,6,11,0,8,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step129019 : Forces 14 118 13 [3,1,0,10,12,6,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158675⟩, True.intro⟩, step158676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158677 : Forces 14 118 14 [3,1,0,10,0,6,11,12,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158678 : Forces 14 118 14 [3,1,13,10,0,6,11,12,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158679 : Forces 14 118 14 [3,1,0,10,13,6,11,12,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step158680 : Forces 14 118 14 [3,1,0,10,0,6,11,12,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129020 : Forces 14 118 13 [3,1,0,10,0,6,11,12,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158678⟩, True.intro⟩, step158679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129021 : Forces 14 118 13 [3,1,0,10,0,6,11,0,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80923 : Forces 14 118 12 [3,1,0,10,0,6,11,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129018⟩, True.intro⟩, step129019⟩, True.intro⟩, True.intro⟩, step129020⟩, True.intro⟩, step129021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129022 : Forces 14 118 13 [3,1,0,10,0,6,0,11,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129023 : Forces 14 118 13 [3,1,12,10,0,6,0,11,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158681 : Forces 14 118 14 [3,1,0,10,12,6,0,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158682 : Forces 14 118 14 [3,1,13,10,12,6,0,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158683 : Forces 14 118 14 [3,1,0,10,12,6,13,11,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step158684 : Forces 14 118 14 [3,1,0,10,12,6,0,11,8,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step129024 : Forces 14 118 13 [3,1,0,10,12,6,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158683⟩, True.intro⟩, True.intro⟩, step158684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158685 : Forces 14 118 14 [3,1,0,10,0,6,12,11,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158686 : Forces 14 118 14 [3,1,13,10,0,6,12,11,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158687 : Forces 14 118 14 [3,1,0,10,13,6,12,11,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step158688 : Forces 14 118 14 [3,1,0,10,0,6,12,11,8,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step129025 : Forces 14 118 13 [3,1,0,10,0,6,12,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158686⟩, True.intro⟩, step158687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129026 : Forces 14 118 13 [3,1,0,10,0,6,0,11,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80924 : Forces 14 118 12 [3,1,0,10,0,6,0,11,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129023⟩, True.intro⟩, step129024⟩, True.intro⟩, step129025⟩, True.intro⟩, True.intro⟩, step129026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80925 : Forces 14 118 12 [3,1,0,10,0,6,0,0,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step42354 : Forces 14 118 11 [3,1,0,10,0,6,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step80920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80921⟩, True.intro⟩, step80922⟩, True.intro⟩, step80923⟩, step80924⟩, True.intro⟩, step80925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42355 : Forces 14 118 11 [3,1,0,0,10,6,0,0,8,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step42356 : Forces 14 118 11 [3,1,0,0,0,6,10,0,8,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step80926 : Forces 14 118 12 [3,1,0,0,0,6,0,10,8,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step80927 : Forces 14 118 12 [3,1,11,0,0,6,0,10,8,0,9,5,2] [] Required := by
  refine priced 10000 [(588,p 0x1b2d4914a41320e61a58841842082102),(2353,p 0x14a5111ce61a2108),(3530,p 0x294a162108)] ?_
  decide +kernel

theorem step129027 : Forces 14 118 13 [3,1,0,11,0,6,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step129028 : Forces 14 118 13 [3,1,12,11,0,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step129029 : Forces 14 118 13 [3,1,0,11,12,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step129030 : Forces 14 118 13 [3,1,0,11,0,6,12,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step129031 : Forces 14 118 13 [3,1,0,11,0,6,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80928 : Forces 14 118 12 [3,1,0,11,0,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129028⟩, True.intro⟩, step129029⟩, True.intro⟩, step129030⟩, True.intro⟩, True.intro⟩, step129031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129032 : Forces 14 118 13 [3,1,0,0,11,6,0,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step129033 : Forces 14 118 13 [3,1,12,0,11,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158689 : Forces 14 118 14 [3,1,0,12,11,6,0,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158690 : Forces 14 118 14 [3,1,13,12,11,6,0,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158691 : Forces 14 118 14 [3,1,0,12,11,6,13,10,8,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step158692 : Forces 14 118 14 [3,1,0,12,11,6,0,10,8,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step129034 : Forces 14 118 13 [3,1,0,12,11,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158691⟩, True.intro⟩, True.intro⟩, step158692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129035 : Forces 14 118 13 [3,1,0,0,11,6,12,10,8,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step129036 : Forces 14 118 13 [3,1,0,0,11,6,0,10,8,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step80929 : Forces 14 118 12 [3,1,0,0,11,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129033⟩, step129034⟩, True.intro⟩, True.intro⟩, step129035⟩, True.intro⟩, True.intro⟩, step129036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129037 : Forces 14 118 13 [3,1,0,0,0,6,11,10,8,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step129038 : Forces 14 118 13 [3,1,12,0,0,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158693 : Forces 14 118 14 [3,1,0,12,0,6,11,10,8,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158694 : Forces 14 118 14 [3,1,13,12,0,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step180310 : Forces 14 118 16 [3,1,0,12,13,6,11,10,8,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step180311 : Forces 14 118 16 [3,1,15,12,13,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step180312 : Forces 14 118 16 [3,1,0,12,13,6,11,10,8,15,9,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step172666 : Forces 14 118 15 [3,1,0,12,13,6,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step180310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158695 : Forces 14 118 14 [3,1,0,12,13,6,11,10,8,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step172666
  decide +kernel

theorem step158696 : Forces 14 118 14 [3,1,0,12,0,6,11,10,8,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step129039 : Forces 14 118 13 [3,1,0,12,0,6,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step158693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158694⟩, True.intro⟩, step158695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129040 : Forces 14 118 13 [3,1,0,0,12,6,11,10,8,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step129041 : Forces 14 118 13 [3,1,0,0,0,6,11,10,8,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step80930 : Forces 14 118 12 [3,1,0,0,0,6,11,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step129037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129038⟩, step129039⟩, step129040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80931 : Forces 14 118 12 [3,1,0,0,0,6,0,10,8,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42357 : Forces 14 118 11 [3,1,0,0,0,6,0,10,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step80926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80927⟩, step80928⟩, step80929⟩, True.intro⟩, step80930⟩, True.intro⟩, True.intro⟩, step80931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42358 : Forces 14 118 11 [3,1,0,0,0,6,0,0,8,10,9,5,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22478 : Forces 14 118 10 [3,1,0,0,0,6,0,0,8,0,9,5,2] [] Required := by
  refine splitGap ?_ step42352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42353⟩, step42354⟩, step42355⟩, True.intro⟩, step42356⟩, step42357⟩, True.intro⟩, step42358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22479 : Forces 14 118 10 [3,1,0,0,0,6,0,0,0,8,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa49cc44f34518828c2),(2,p 0x1b356a2aaa641cc3cd24418820c2),(2,p 0x356b269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22480 : Forces 14 118 10 [3,1,9,0,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0xd9ab51b65528e62278c41862083102),(833,p 0xd9ab51555120e61e58841842082102),(417,p 0x16b59544f1ce61a2108),(416,p 0x1344739c294a)] ?_
  decide +kernel

theorem step22481 : Forces 14 118 10 [3,1,0,9,0,6,0,0,0,8,0,5,2] [] Required := by
  refine priced 10004 [(108,p 0xd9ab51b6d528e626414834618830c2),(161,p 0xd9ab51b5d528e622414834618830c2),(161,p 0xd9ab51b5d524e622394834618830c2),(645,p 0xd9ab51755320e61e314824418820c2),(162,p 0xd9ab51555320e61e314824418820c2)] ?_
  decide +kernel

end Pure14L118
