import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97369 : Forces 13 101 10 [4,1,0,0,0,3,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step249959 : Forces 13 101 12 [4,1,9,0,0,3,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step249960 : Forces 13 101 12 [4,1,9,11,0,3,0,0,7,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x1931493299273111ca40c51862883142),(4,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step249961 : Forces 13 101 12 [4,1,9,0,11,3,0,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step249962 : Forces 13 101 12 [4,1,9,0,0,3,11,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step346963 : Forces 13 101 13 [4,1,9,0,0,3,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step402854 : Forces 13 101 14 [4,1,9,12,0,3,0,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step402855 : Forces 13 101 14 [4,1,9,12,13,3,0,11,7,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step402856 : Forces 13 101 14 [4,1,9,12,0,3,13,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629229481e3148),(2,p 0xa528314a)] ?_
  decide +kernel

theorem step402857 : Forces 13 101 14 [4,1,9,12,0,3,0,11,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step346964 : Forces 13 101 13 [4,1,9,12,0,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step402854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402855⟩, True.intro⟩, step402856⟩, True.intro⟩, True.intro⟩, step402857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346965 : Forces 13 101 13 [4,1,9,0,12,3,0,11,7,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520992730839468c41862082902),(1429,p 0x5a943c73982108),(714,p 0x52943c73982108)] ?_
  decide +kernel

theorem step346966 : Forces 13 101 13 [4,1,9,0,0,3,12,11,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629229481e68841842082102),(2,p 0x294a1a2108)] ?_
  decide +kernel

theorem step346967 : Forces 13 101 13 [4,1,9,0,0,3,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step249963 : Forces 13 101 12 [4,1,9,0,0,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step346963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346964⟩, step346965⟩, True.intro⟩, step346966⟩, True.intro⟩, True.intro⟩, step346967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249964 : Forces 13 101 12 [4,1,9,0,0,3,0,0,7,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x4cf1ce61a2108)] ?_
  decide +kernel

theorem step163238 : Forces 13 101 11 [4,1,9,0,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step249960⟩, step249961⟩, True.intro⟩, step249962⟩, step249963⟩, True.intro⟩, step249964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97370 : Forces 13 101 10 [4,1,9,0,0,3,0,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step163238
  decide +kernel

theorem step163239 : Forces 13 101 11 [4,1,0,9,0,3,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163240 : Forces 13 101 11 [4,1,10,9,0,3,0,0,7,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x1931493299273111ca40c51862883142),(4,p 0x3262924d320e61e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step249965 : Forces 13 101 12 [4,1,0,9,10,3,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step249966 : Forces 13 101 12 [4,1,11,9,10,3,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step346968 : Forces 13 101 13 [4,1,0,9,10,3,11,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346969 : Forces 13 101 13 [4,1,12,9,10,3,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step346970 : Forces 13 101 13 [4,1,0,9,10,3,11,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step346971 : Forces 13 101 13 [4,1,0,9,10,3,11,0,7,12,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step249967 : Forces 13 101 12 [4,1,0,9,10,3,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step346968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346970⟩, True.intro⟩, step346971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346972 : Forces 13 101 13 [4,1,0,9,10,3,0,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346973 : Forces 13 101 13 [4,1,12,9,10,3,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step346974 : Forces 13 101 13 [4,1,0,9,10,3,12,11,7,0,6,2] [] Required := by
  refine priced 41 [(2,p 0xc98a48c520528e34618828c2),(3,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step346975 : Forces 13 101 13 [4,1,0,9,10,3,0,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step249968 : Forces 13 101 12 [4,1,0,9,10,3,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step346972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346974⟩, True.intro⟩, True.intro⟩, step346975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249969 : Forces 13 101 12 [4,1,0,9,10,3,0,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163241 : Forces 13 101 11 [4,1,0,9,10,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249967⟩, step249968⟩, True.intro⟩, step249969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249970 : Forces 13 101 12 [4,1,0,9,0,3,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step249971 : Forces 13 101 12 [4,1,11,9,0,3,10,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step346976 : Forces 13 101 13 [4,1,0,9,11,3,10,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step346977 : Forces 13 101 13 [4,1,12,9,11,3,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step346978 : Forces 13 101 13 [4,1,0,9,11,3,10,12,7,0,6,2] [] Required := by
  refine priced 41 [(2,p 0xc98a48c520528e34618828c2),(3,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step346979 : Forces 13 101 13 [4,1,0,9,11,3,10,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step249972 : Forces 13 101 12 [4,1,0,9,11,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step346976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346978⟩, True.intro⟩, step346979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249973 : Forces 13 101 12 [4,1,0,9,0,3,10,11,7,0,6,2] [] Required := by
  refine priced 10002 [(238,p 0xc98a48c520528e294626414834618830c2),(238,p 0x326292294822394824418820c2),(953,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step249974 : Forces 13 101 12 [4,1,0,9,0,3,10,0,7,11,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step163242 : Forces 13 101 11 [4,1,0,9,0,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249971⟩, True.intro⟩, step249972⟩, True.intro⟩, True.intro⟩, step249973⟩, True.intro⟩, step249974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249975 : Forces 13 101 12 [4,1,0,9,0,3,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step249976 : Forces 13 101 12 [4,1,11,9,0,3,0,10,7,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0xc98a48c52099273111ca40c51862883142),(869,p 0x19314914a41324e61e3148)] ?_
  decide +kernel

theorem step346980 : Forces 13 101 13 [4,1,0,9,11,3,0,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346981 : Forces 13 101 13 [4,1,12,9,11,3,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step346982 : Forces 13 101 13 [4,1,0,9,11,3,12,10,7,0,6,2] [] Required := by
  refine priced 41 [(2,p 0xc98a48c520528e34618828c2),(3,p 0x64c524529024418820c2)] ?_
  decide +kernel

theorem step346983 : Forces 13 101 13 [4,1,0,9,11,3,0,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step249977 : Forces 13 101 12 [4,1,0,9,11,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step346980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346982⟩, True.intro⟩, True.intro⟩, step346983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346984 : Forces 13 101 13 [4,1,0,9,0,3,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step346985 : Forces 13 101 13 [4,1,12,9,0,3,11,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step346986 : Forces 13 101 13 [4,1,0,9,12,3,11,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step346987 : Forces 13 101 13 [4,1,0,9,0,3,11,10,7,12,6,2] [] Required := by
  refine priced 5 [(1,p 0x1e314824418818c2)] ?_
  decide +kernel

theorem step249978 : Forces 13 101 12 [4,1,0,9,0,3,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step346984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346985⟩, True.intro⟩, step346986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249979 : Forces 13 101 12 [4,1,0,9,0,3,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163243 : Forces 13 101 11 [4,1,0,9,0,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step249975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249976⟩, True.intro⟩, step249977⟩, True.intro⟩, step249978⟩, True.intro⟩, True.intro⟩, step249979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163244 : Forces 13 101 11 [4,1,0,9,0,3,0,0,7,10,6,2] [] Required := by
  refine priced 5 [(1,p 0x55120e61e314824418818c2)] ?_
  decide +kernel

theorem step97371 : Forces 13 101 10 [4,1,0,9,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163240⟩, True.intro⟩, step163241⟩, True.intro⟩, step163242⟩, step163243⟩, True.intro⟩, step163244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163245 : Forces 13 101 11 [4,1,0,0,9,3,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step163246 : Forces 13 101 11 [4,1,10,0,9,3,0,0,7,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x19314932992730839478c41862083102),(715,p 0x529444739c2108),(2142,p 0x294a2239ce),(715,p 0xa52839ce)] ?_
  decide +kernel

theorem step249980 : Forces 13 101 12 [4,1,0,10,9,3,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step249981 : Forces 13 101 12 [4,1,11,10,9,3,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step402858 : Forces 13 101 14 [4,1,0,10,9,3,11,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step402859 : Forces 13 101 14 [4,1,13,10,9,3,11,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step402860 : Forces 13 101 14 [4,1,0,10,9,3,11,13,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c528c34618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step402861 : Forces 13 101 14 [4,1,0,10,9,3,11,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step346988 : Forces 13 101 13 [4,1,0,10,9,3,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step402858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402860⟩, True.intro⟩, step402861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249982 : Forces 13 101 12 [4,1,0,10,9,3,11,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step346988
  decide +kernel

theorem step249983 : Forces 13 101 12 [4,1,0,10,9,3,0,11,7,0,6,2] [] Required := by
  refine priced 9998 [(571,p 0xc98a48c520a94730939441c834618830c2),(286,p 0xc98a48c520992730839439c834618828c2)] ?_
  decide +kernel

theorem step249984 : Forces 13 101 12 [4,1,0,10,9,3,0,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163247 : Forces 13 101 11 [4,1,0,10,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249982⟩, step249983⟩, True.intro⟩, step249984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249985 : Forces 13 101 12 [4,1,0,0,9,3,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step249986 : Forces 13 101 12 [4,1,11,0,9,3,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step431558 : Forces 13 101 15 [4,1,0,11,9,3,10,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431559 : Forces 13 101 15 [4,1,14,11,9,3,10,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step431560 : Forces 13 101 15 [4,1,0,11,9,3,10,14,7,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step431561 : Forces 13 101 15 [4,1,0,11,9,3,10,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step402862 : Forces 13 101 14 [4,1,0,11,9,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step431558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431560⟩, True.intro⟩, step431561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346989 : Forces 13 101 13 [4,1,0,11,9,3,10,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step402862
  decide +kernel

theorem step249987 : Forces 13 101 12 [4,1,0,11,9,3,10,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step346989
  decide +kernel

theorem step431562 : Forces 13 101 15 [4,1,0,0,9,3,10,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step449115 : Forces 13 101 17 [4,1,14,0,9,3,10,11,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449116 : Forces 13 101 17 [4,1,14,16,9,3,10,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step449117 : Forces 13 101 17 [4,1,14,0,9,3,10,11,7,16,6,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step444255 : Forces 13 101 16 [4,1,14,0,9,3,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step449115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431563 : Forces 13 101 15 [4,1,14,0,9,3,10,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step444255
  decide +kernel

theorem step431564 : Forces 13 101 15 [4,1,0,14,9,3,10,11,7,0,6,2] [] Required := by
  refine priced 10002 [(370,p 0x326292314818a38c518528a3c718838c2),(371,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step431565 : Forces 13 101 15 [4,1,0,0,9,3,10,11,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step402863 : Forces 13 101 14 [4,1,0,0,9,3,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step431562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431563⟩, step431564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346990 : Forces 13 101 13 [4,1,0,0,9,3,10,11,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step402863
  decide +kernel

theorem step249988 : Forces 13 101 12 [4,1,0,0,9,3,10,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step346990
  decide +kernel

theorem step249989 : Forces 13 101 12 [4,1,0,0,9,3,10,0,7,11,6,2] [] Required := by
  refine priced 5 [(1,p 0x13250710830d24418818c2)] ?_
  decide +kernel

theorem step163248 : Forces 13 101 11 [4,1,0,0,9,3,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249986⟩, step249987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249988⟩, True.intro⟩, step249989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249990 : Forces 13 101 12 [4,1,0,0,9,3,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step249991 : Forces 13 101 12 [4,1,11,0,9,3,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step249992 : Forces 13 101 12 [4,1,0,11,9,3,0,10,7,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step402864 : Forces 13 101 14 [4,1,0,0,9,3,11,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step402865 : Forces 13 101 14 [4,1,13,0,9,3,11,10,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step402866 : Forces 13 101 14 [4,1,0,13,9,3,11,10,7,0,6,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step402867 : Forces 13 101 14 [4,1,0,0,9,3,11,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step346991 : Forces 13 101 13 [4,1,0,0,9,3,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step402864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402865⟩, step402866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249993 : Forces 13 101 12 [4,1,0,0,9,3,11,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step346991
  decide +kernel

theorem step249994 : Forces 13 101 12 [4,1,0,0,9,3,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163249 : Forces 13 101 11 [4,1,0,0,9,3,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step249990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249991⟩, step249992⟩, True.intro⟩, True.intro⟩, step249993⟩, True.intro⟩, True.intro⟩, step249994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163250 : Forces 13 101 11 [4,1,0,0,9,3,0,0,7,10,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step97372 : Forces 13 101 10 [4,1,0,0,9,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163246⟩, step163247⟩, True.intro⟩, True.intro⟩, step163248⟩, step163249⟩, True.intro⟩, step163250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163251 : Forces 13 101 11 [4,1,0,0,0,3,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step163252 : Forces 13 101 11 [4,1,10,0,0,3,9,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step163253 : Forces 13 101 11 [4,1,0,10,0,3,9,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step249995 : Forces 13 101 12 [4,1,0,0,10,3,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step249996 : Forces 13 101 12 [4,1,11,0,10,3,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step431566 : Forces 13 101 15 [4,1,0,11,10,3,9,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step431567 : Forces 13 101 15 [4,1,14,11,10,3,9,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step431568 : Forces 13 101 15 [4,1,0,11,10,3,9,14,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step431569 : Forces 13 101 15 [4,1,0,11,10,3,9,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step402868 : Forces 13 101 14 [4,1,0,11,10,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step431566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431568⟩, True.intro⟩, step431569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346992 : Forces 13 101 13 [4,1,0,11,10,3,9,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step402868
  decide +kernel

theorem step249997 : Forces 13 101 12 [4,1,0,11,10,3,9,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step346992
  decide +kernel

theorem step249998 : Forces 13 101 12 [4,1,0,0,10,3,9,11,7,0,6,2] [] Required := by
  refine priced 9998 [(385,p 0x19314914a40f24418820c2),(384,p 0x19314914a40d24418820c2),(769,p 0xc98a48d24418820c2),(385,p 0x48e18c4)] ?_
  decide +kernel

theorem step249999 : Forces 13 101 12 [4,1,0,0,10,3,9,0,7,11,6,2] [] Required := by
  refine priced 5 [(1,p 0x13250710830d24418818c2)] ?_
  decide +kernel

theorem step163254 : Forces 13 101 11 [4,1,0,0,10,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step249995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249996⟩, step249997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249998⟩, True.intro⟩, step249999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163255 : Forces 13 101 11 [4,1,0,0,0,3,9,10,7,0,6,2] [] Required := by
  refine priced 9999 [(741,p 0x64c524529044f24418820c2),(370,p 0x64c524529044d24418820c2),(370,p 0x325a923cd24418820c2),(371,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163256 : Forces 13 101 11 [4,1,0,0,0,3,9,0,7,10,6,2] [] Required := by
  refine priced 10000 [(370,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step97373 : Forces 13 101 10 [4,1,0,0,0,3,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163252⟩, step163253⟩, step163254⟩, True.intro⟩, True.intro⟩, step163255⟩, True.intro⟩, step163256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163257 : Forces 13 101 11 [4,1,0,0,0,3,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step346993 : Forces 13 101 13 [4,1,10,0,0,3,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step402869 : Forces 13 101 14 [4,1,10,12,0,3,0,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step402870 : Forces 13 101 14 [4,1,10,12,13,3,0,9,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step402871 : Forces 13 101 14 [4,1,10,12,0,3,13,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step402872 : Forces 13 101 14 [4,1,10,12,0,3,0,9,7,13,6,2] [] Required := by
  refine priced 4 [(1,p 0x1120e61a3148)] ?_
  decide +kernel

theorem step346994 : Forces 13 101 13 [4,1,10,12,0,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step402869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402870⟩, True.intro⟩, step402871⟩, True.intro⟩, True.intro⟩, step402872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step346995 : Forces 13 101 13 [4,1,10,0,12,3,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step346996 : Forces 13 101 13 [4,1,10,0,0,3,12,9,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step346997 : Forces 13 101 13 [4,1,10,0,0,3,0,9,7,12,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61a58841842082102),(1428,p 0xf1ce61a2108),(1429,p 0x1ce71a2108)] ?_
  decide +kernel

theorem step250000 : Forces 13 101 12 [4,1,10,0,0,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step346993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346994⟩, step346995⟩, True.intro⟩, step346996⟩, True.intro⟩, True.intro⟩, step346997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163258 : Forces 13 101 11 [4,1,10,0,0,3,0,9,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250000
  decide +kernel

theorem step250001 : Forces 13 101 12 [4,1,0,10,0,3,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250002 : Forces 13 101 12 [4,1,11,10,0,3,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step346998 : Forces 13 101 13 [4,1,0,10,11,3,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step346999 : Forces 13 101 13 [4,1,12,10,11,3,0,9,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step347000 : Forces 13 101 13 [4,1,0,10,11,3,12,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step347001 : Forces 13 101 13 [4,1,0,10,11,3,0,9,7,12,6,2] [] Required := by
  refine priced 9999 [(435,p 0x992730839439c834618828c2),(869,p 0x4c939839ca24418820c2)] ?_
  decide +kernel

theorem step250003 : Forces 13 101 12 [4,1,0,10,11,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step346998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347000⟩, True.intro⟩, True.intro⟩, step347001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250004 : Forces 13 101 12 [4,1,0,10,0,3,11,9,7,0,6,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c520528e294626414834618830c2),(778,p 0x32629229481e314824418820c2),(222,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step250005 : Forces 13 101 12 [4,1,0,10,0,3,0,9,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163259 : Forces 13 101 11 [4,1,0,10,0,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step250001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250002⟩, True.intro⟩, step250003⟩, True.intro⟩, step250004⟩, True.intro⟩, True.intro⟩, step250005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250006 : Forces 13 101 12 [4,1,0,0,10,3,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step250007 : Forces 13 101 12 [4,1,11,0,10,3,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step347002 : Forces 13 101 13 [4,1,0,11,10,3,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step347003 : Forces 13 101 13 [4,1,12,11,10,3,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step347004 : Forces 13 101 13 [4,1,0,11,10,3,12,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step431570 : Forces 13 101 15 [4,1,0,11,10,3,0,9,7,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step431571 : Forces 13 101 15 [4,1,14,11,10,3,0,9,7,12,6,2] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step431572 : Forces 13 101 15 [4,1,0,11,10,3,14,9,7,12,6,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step402873 : Forces 13 101 14 [4,1,0,11,10,3,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step431570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347005 : Forces 13 101 13 [4,1,0,11,10,3,0,9,7,12,6,2] [] Required := by
  refine advance 4 6 ?_ step402873
  decide +kernel

theorem step250008 : Forces 13 101 12 [4,1,0,11,10,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step347002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347004⟩, True.intro⟩, True.intro⟩, step347005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250009 : Forces 13 101 12 [4,1,0,0,10,3,11,9,7,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x64c5246290294714a31134618830c2),(3,p 0x19314914a40d24418820c2),(1,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step250010 : Forces 13 101 12 [4,1,0,0,10,3,0,9,7,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step163260 : Forces 13 101 11 [4,1,0,0,10,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step250006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250007⟩, step250008⟩, True.intro⟩, True.intro⟩, step250009⟩, True.intro⟩, True.intro⟩, step250010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163261 : Forces 13 101 11 [4,1,0,0,0,3,10,9,7,0,6,2] [] Required := by
  refine priced 10000 [(133,p 0xc98a48c520528e4d134618830c2),(1067,p 0x64c524529044d24418820c2),(267,p 0x3252923cd24418820c2),(133,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163262 : Forces 13 101 11 [4,1,0,0,0,3,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step97374 : Forces 13 101 10 [4,1,0,0,0,3,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step163257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163258⟩, step163259⟩, step163260⟩, True.intro⟩, step163261⟩, True.intro⟩, True.intro⟩, step163262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97375 : Forces 13 101 10 [4,1,0,0,0,3,0,0,7,9,6,2] [] Required := by
  refine priced 5 [(1,p 0xaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step47455 : Forces 13 101 9 [4,1,0,0,0,3,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step97369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97370⟩, step97371⟩, step97372⟩, True.intro⟩, step97373⟩, step97374⟩, True.intro⟩, step97375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20695 : Forces 13 101 8 [4,1,0,0,0,3,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47455
  decide +kernel

end Pure13L101
