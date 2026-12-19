import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step83482 : Forces 13 101 10 [1,4,0,7,0,0,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step83483 : Forces 13 101 10 [1,4,9,7,0,0,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a4934cf3462902946),(1666,p 0x2679a294a),(1667,p 0x1e318c)] ?_
  decide +kernel

theorem step144391 : Forces 13 101 11 [1,4,0,7,9,0,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step144392 : Forces 13 101 11 [1,4,10,7,9,0,0,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step222579 : Forces 13 101 12 [1,4,0,7,9,10,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222580 : Forces 13 101 12 [1,4,11,7,9,10,0,0,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315952 : Forces 13 101 13 [1,4,0,7,9,10,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315953 : Forces 13 101 13 [1,4,12,7,9,10,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step315954 : Forces 13 101 13 [1,4,0,7,9,10,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step315955 : Forces 13 101 13 [1,4,0,7,9,10,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step222581 : Forces 13 101 12 [1,4,0,7,9,10,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step315952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315954⟩, True.intro⟩, step315955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315956 : Forces 13 101 13 [1,4,0,7,9,10,0,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315957 : Forces 13 101 13 [1,4,12,7,9,10,0,11,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step315958 : Forces 13 101 13 [1,4,0,7,9,10,12,11,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step315959 : Forces 13 101 13 [1,4,0,7,9,10,0,11,3,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step222582 : Forces 13 101 12 [1,4,0,7,9,10,0,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step315956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315958⟩, True.intro⟩, True.intro⟩, step315959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222583 : Forces 13 101 12 [1,4,0,7,9,10,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step144393 : Forces 13 101 11 [1,4,0,7,9,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222581⟩, step222582⟩, True.intro⟩, step222583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222584 : Forces 13 101 12 [1,4,0,7,9,0,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222585 : Forces 13 101 12 [1,4,11,7,9,0,10,0,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315960 : Forces 13 101 13 [1,4,0,7,9,11,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315961 : Forces 13 101 13 [1,4,12,7,9,11,10,0,3,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step385768 : Forces 13 101 14 [1,4,0,7,9,11,10,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385769 : Forces 13 101 14 [1,4,13,7,9,11,10,12,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step385770 : Forces 13 101 14 [1,4,0,7,9,11,10,12,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step315962 : Forces 13 101 13 [1,4,0,7,9,11,10,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315963 : Forces 13 101 13 [1,4,0,7,9,11,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222586 : Forces 13 101 12 [1,4,0,7,9,11,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step315960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315962⟩, True.intro⟩, step315963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315964 : Forces 13 101 13 [1,4,0,7,9,0,10,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315965 : Forces 13 101 13 [1,4,12,7,9,0,10,11,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step315966 : Forces 13 101 13 [1,4,0,7,9,12,10,11,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step315967 : Forces 13 101 13 [1,4,0,7,9,0,10,11,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step222587 : Forces 13 101 12 [1,4,0,7,9,0,10,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step315964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315965⟩, True.intro⟩, True.intro⟩, step315966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315968 : Forces 13 101 13 [1,4,0,7,9,0,10,0,3,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315969 : Forces 13 101 13 [1,4,12,7,9,0,10,0,3,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step315970 : Forces 13 101 13 [1,4,0,7,9,12,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step315971 : Forces 13 101 13 [1,4,0,7,9,0,10,12,3,11,6,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step222588 : Forces 13 101 12 [1,4,0,7,9,0,10,0,3,11,6,2] [] Required := by
  refine splitGap ?_ step315968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315969⟩, True.intro⟩, True.intro⟩, step315970⟩, True.intro⟩, step315971⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144394 : Forces 13 101 11 [1,4,0,7,9,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222585⟩, True.intro⟩, True.intro⟩, step222586⟩, True.intro⟩, step222587⟩, True.intro⟩, step222588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222589 : Forces 13 101 12 [1,4,0,7,9,0,0,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step222590 : Forces 13 101 12 [1,4,11,7,9,0,0,10,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315972 : Forces 13 101 13 [1,4,0,7,9,11,0,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315973 : Forces 13 101 13 [1,4,12,7,9,11,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step423067 : Forces 13 101 15 [1,4,0,7,9,11,12,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423068 : Forces 13 101 15 [1,4,14,7,9,11,12,10,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step423069 : Forces 13 101 15 [1,4,0,7,9,11,12,10,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385771 : Forces 13 101 14 [1,4,0,7,9,11,12,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315974 : Forces 13 101 13 [1,4,0,7,9,11,12,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385771
  decide +kernel

theorem step315975 : Forces 13 101 13 [1,4,0,7,9,11,0,10,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222591 : Forces 13 101 12 [1,4,0,7,9,11,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step315972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315974⟩, True.intro⟩, True.intro⟩, step315975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315976 : Forces 13 101 13 [1,4,0,7,9,0,11,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step315977 : Forces 13 101 13 [1,4,12,7,9,0,11,10,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step315978 : Forces 13 101 13 [1,4,0,7,9,12,11,10,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step315979 : Forces 13 101 13 [1,4,0,7,9,0,11,10,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step222592 : Forces 13 101 12 [1,4,0,7,9,0,11,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step315976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315977⟩, True.intro⟩, True.intro⟩, step315978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222593 : Forces 13 101 12 [1,4,0,7,9,0,0,10,3,11,6,2] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step144395 : Forces 13 101 11 [1,4,0,7,9,0,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222590⟩, True.intro⟩, True.intro⟩, step222591⟩, step222592⟩, True.intro⟩, True.intro⟩, step222593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144396 : Forces 13 101 11 [1,4,0,7,9,0,0,0,3,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step83484 : Forces 13 101 10 [1,4,0,7,9,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144392⟩, True.intro⟩, True.intro⟩, step144393⟩, step144394⟩, step144395⟩, True.intro⟩, step144396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144397 : Forces 13 101 11 [1,4,0,7,0,9,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222594 : Forces 13 101 12 [1,4,10,7,0,9,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step222595 : Forces 13 101 12 [1,4,10,7,11,9,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step315980 : Forces 13 101 13 [1,4,10,7,0,9,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315981 : Forces 13 101 13 [1,4,10,7,12,9,11,0,3,0,6,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step315982 : Forces 13 101 13 [1,4,10,7,0,9,11,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step315983 : Forces 13 101 13 [1,4,10,7,0,9,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222596 : Forces 13 101 12 [1,4,10,7,0,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step315980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315981⟩, True.intro⟩, True.intro⟩, step315982⟩, True.intro⟩, step315983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222597 : Forces 13 101 12 [1,4,10,7,0,9,0,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222598 : Forces 13 101 12 [1,4,10,7,0,9,0,0,3,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step144398 : Forces 13 101 11 [1,4,10,7,0,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222595⟩, True.intro⟩, step222596⟩, step222597⟩, True.intro⟩, step222598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222599 : Forces 13 101 12 [1,4,0,7,10,9,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222600 : Forces 13 101 12 [1,4,11,7,10,9,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step315984 : Forces 13 101 13 [1,4,0,7,10,9,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315985 : Forces 13 101 13 [1,4,12,7,10,9,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step315986 : Forces 13 101 13 [1,4,0,7,10,9,11,12,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step315987 : Forces 13 101 13 [1,4,0,7,10,9,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222601 : Forces 13 101 12 [1,4,0,7,10,9,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step315984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315986⟩, True.intro⟩, step315987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315988 : Forces 13 101 13 [1,4,0,7,10,9,0,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315989 : Forces 13 101 13 [1,4,12,7,10,9,0,11,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step315990 : Forces 13 101 13 [1,4,0,7,10,9,12,11,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step315991 : Forces 13 101 13 [1,4,0,7,10,9,0,11,3,12,6,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step222602 : Forces 13 101 12 [1,4,0,7,10,9,0,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step315988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315990⟩, True.intro⟩, True.intro⟩, step315991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222603 : Forces 13 101 12 [1,4,0,7,10,9,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step144399 : Forces 13 101 11 [1,4,0,7,10,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222601⟩, step222602⟩, True.intro⟩, step222603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222604 : Forces 13 101 12 [1,4,0,7,0,9,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step315992 : Forces 13 101 13 [1,4,11,7,0,9,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step315993 : Forces 13 101 13 [1,4,11,7,12,9,10,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step315994 : Forces 13 101 13 [1,4,11,7,0,9,10,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step315995 : Forces 13 101 13 [1,4,11,7,0,9,10,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step222605 : Forces 13 101 12 [1,4,11,7,0,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step315992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315993⟩, True.intro⟩, True.intro⟩, step315994⟩, True.intro⟩, step315995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315996 : Forces 13 101 13 [1,4,0,7,11,9,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315997 : Forces 13 101 13 [1,4,12,7,11,9,10,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step385772 : Forces 13 101 14 [1,4,0,7,11,9,10,12,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385773 : Forces 13 101 14 [1,4,13,7,11,9,10,12,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step385774 : Forces 13 101 14 [1,4,0,7,11,9,10,12,3,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step315998 : Forces 13 101 13 [1,4,0,7,11,9,10,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step385772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315999 : Forces 13 101 13 [1,4,0,7,11,9,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222606 : Forces 13 101 12 [1,4,0,7,11,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step315996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315998⟩, True.intro⟩, step315999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316000 : Forces 13 101 13 [1,4,0,7,0,9,10,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316001 : Forces 13 101 13 [1,4,12,7,0,9,10,11,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step316002 : Forces 13 101 13 [1,4,0,7,12,9,10,11,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step316003 : Forces 13 101 13 [1,4,0,7,0,9,10,11,3,12,6,2] [] Required := by
  refine collision 6 8 8 11 21 ?_
  decide +kernel

theorem step222607 : Forces 13 101 12 [1,4,0,7,0,9,10,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316001⟩, True.intro⟩, step316002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222608 : Forces 13 101 12 [1,4,0,7,0,9,10,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step144400 : Forces 13 101 11 [1,4,0,7,0,9,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222605⟩, True.intro⟩, step222606⟩, True.intro⟩, True.intro⟩, step222607⟩, True.intro⟩, step222608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222609 : Forces 13 101 12 [1,4,0,7,0,9,0,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step316004 : Forces 13 101 13 [1,4,11,7,0,9,0,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step423070 : Forces 13 101 15 [1,4,11,7,12,9,0,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423071 : Forces 13 101 15 [1,4,11,7,12,9,14,10,3,0,6,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step423072 : Forces 13 101 15 [1,4,11,7,12,9,0,10,3,14,6,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step385775 : Forces 13 101 14 [1,4,11,7,12,9,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423071⟩, True.intro⟩, True.intro⟩, step423072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316005 : Forces 13 101 13 [1,4,11,7,12,9,0,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385775
  decide +kernel

theorem step316006 : Forces 13 101 13 [1,4,11,7,0,9,12,10,3,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step316007 : Forces 13 101 13 [1,4,11,7,0,9,0,10,3,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step222610 : Forces 13 101 12 [1,4,11,7,0,9,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316005⟩, True.intro⟩, step316006⟩, True.intro⟩, True.intro⟩, step316007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316008 : Forces 13 101 13 [1,4,0,7,11,9,0,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step423073 : Forces 13 101 15 [1,4,12,7,11,9,0,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step423074 : Forces 13 101 15 [1,4,12,7,11,9,14,10,3,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step423075 : Forces 13 101 15 [1,4,12,7,11,9,0,10,3,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step385776 : Forces 13 101 14 [1,4,12,7,11,9,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423074⟩, True.intro⟩, True.intro⟩, step423075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316009 : Forces 13 101 13 [1,4,12,7,11,9,0,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385776
  decide +kernel

theorem step423076 : Forces 13 101 15 [1,4,0,7,11,9,12,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423077 : Forces 13 101 15 [1,4,14,7,11,9,12,10,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step423078 : Forces 13 101 15 [1,4,0,7,11,9,12,10,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385777 : Forces 13 101 14 [1,4,0,7,11,9,12,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316010 : Forces 13 101 13 [1,4,0,7,11,9,12,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385777
  decide +kernel

theorem step316011 : Forces 13 101 13 [1,4,0,7,11,9,0,10,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step222611 : Forces 13 101 12 [1,4,0,7,11,9,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316010⟩, True.intro⟩, True.intro⟩, step316011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316012 : Forces 13 101 13 [1,4,0,7,0,9,11,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316013 : Forces 13 101 13 [1,4,12,7,0,9,11,10,3,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step316014 : Forces 13 101 13 [1,4,0,7,12,9,11,10,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step316015 : Forces 13 101 13 [1,4,0,7,0,9,11,10,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222612 : Forces 13 101 12 [1,4,0,7,0,9,11,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316013⟩, True.intro⟩, step316014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222613 : Forces 13 101 12 [1,4,0,7,0,9,0,10,3,11,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144401 : Forces 13 101 11 [1,4,0,7,0,9,0,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222610⟩, True.intro⟩, step222611⟩, True.intro⟩, step222612⟩, True.intro⟩, True.intro⟩, step222613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144402 : Forces 13 101 11 [1,4,0,7,0,9,0,0,3,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x5d31ce61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step83485 : Forces 13 101 10 [1,4,0,7,0,9,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144398⟩, True.intro⟩, step144399⟩, True.intro⟩, step144400⟩, step144401⟩, True.intro⟩, step144402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144403 : Forces 13 101 11 [1,4,0,7,0,0,9,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step222614 : Forces 13 101 12 [1,4,10,7,0,0,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step222615 : Forces 13 101 12 [1,4,10,7,11,0,9,0,3,0,6,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step316016 : Forces 13 101 13 [1,4,10,7,0,11,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316017 : Forces 13 101 13 [1,4,10,7,12,11,9,0,3,0,6,2] [] Required := by
  refine priced 9999 [(1304,p 0x3262924c941c4a0c),(435,p 0x325a924c941c420c)] ?_
  decide +kernel

theorem step316018 : Forces 13 101 13 [1,4,10,7,0,11,9,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316019 : Forces 13 101 13 [1,4,10,7,0,11,9,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222616 : Forces 13 101 12 [1,4,10,7,0,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316017⟩, True.intro⟩, True.intro⟩, step316018⟩, True.intro⟩, step316019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222617 : Forces 13 101 12 [1,4,10,7,0,0,9,11,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step222618 : Forces 13 101 12 [1,4,10,7,0,0,9,0,3,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step144404 : Forces 13 101 11 [1,4,10,7,0,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222615⟩, step222616⟩, True.intro⟩, step222617⟩, True.intro⟩, step222618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222619 : Forces 13 101 12 [1,4,0,7,10,0,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222620 : Forces 13 101 12 [1,4,11,7,10,0,9,0,3,0,6,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step316020 : Forces 13 101 13 [1,4,0,7,10,11,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316021 : Forces 13 101 13 [1,4,12,7,10,11,9,0,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step316022 : Forces 13 101 13 [1,4,0,7,10,11,9,12,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step316023 : Forces 13 101 13 [1,4,0,7,10,11,9,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222621 : Forces 13 101 12 [1,4,0,7,10,11,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316022⟩, True.intro⟩, step316023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316024 : Forces 13 101 13 [1,4,0,7,10,0,9,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step316025 : Forces 13 101 13 [1,4,12,7,10,0,9,11,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step385778 : Forces 13 101 14 [1,4,0,7,10,12,9,11,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step385779 : Forces 13 101 14 [1,4,13,7,10,12,9,11,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step385780 : Forces 13 101 14 [1,4,0,7,10,12,9,11,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316026 : Forces 13 101 13 [1,4,0,7,10,12,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step385778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316027 : Forces 13 101 13 [1,4,0,7,10,0,9,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step222622 : Forces 13 101 12 [1,4,0,7,10,0,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316025⟩, True.intro⟩, True.intro⟩, step316026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222623 : Forces 13 101 12 [1,4,0,7,10,0,9,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step144405 : Forces 13 101 11 [1,4,0,7,10,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222620⟩, True.intro⟩, True.intro⟩, step222621⟩, True.intro⟩, step222622⟩, True.intro⟩, step222623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222624 : Forces 13 101 12 [1,4,0,7,0,10,9,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step316028 : Forces 13 101 13 [1,4,11,7,0,10,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step316029 : Forces 13 101 13 [1,4,11,7,12,10,9,0,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316030 : Forces 13 101 13 [1,4,11,7,0,10,9,12,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step316031 : Forces 13 101 13 [1,4,11,7,0,10,9,0,3,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step222625 : Forces 13 101 12 [1,4,11,7,0,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316029⟩, True.intro⟩, True.intro⟩, step316030⟩, True.intro⟩, step316031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316032 : Forces 13 101 13 [1,4,0,7,11,10,9,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316033 : Forces 13 101 13 [1,4,12,7,11,10,9,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step316034 : Forces 13 101 13 [1,4,0,7,11,10,9,12,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step316035 : Forces 13 101 13 [1,4,0,7,11,10,9,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step222626 : Forces 13 101 12 [1,4,0,7,11,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316034⟩, True.intro⟩, step316035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316036 : Forces 13 101 13 [1,4,0,7,0,10,9,11,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316037 : Forces 13 101 13 [1,4,12,7,0,10,9,11,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step316038 : Forces 13 101 13 [1,4,0,7,12,10,9,11,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step316039 : Forces 13 101 13 [1,4,0,7,0,10,9,11,3,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step222627 : Forces 13 101 12 [1,4,0,7,0,10,9,11,3,0,6,2] [] Required := by
  refine splitGap ?_ step316036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316037⟩, True.intro⟩, step316038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222628 : Forces 13 101 12 [1,4,0,7,0,10,9,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step144406 : Forces 13 101 11 [1,4,0,7,0,10,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222625⟩, True.intro⟩, step222626⟩, True.intro⟩, True.intro⟩, step222627⟩, True.intro⟩, step222628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222629 : Forces 13 101 12 [1,4,0,7,0,0,9,10,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step222630 : Forces 13 101 12 [1,4,11,7,0,0,9,10,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step316040 : Forces 13 101 13 [1,4,0,7,11,0,9,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step316041 : Forces 13 101 13 [1,4,12,7,11,0,9,10,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step423079 : Forces 13 101 15 [1,4,0,7,11,12,9,10,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423080 : Forces 13 101 15 [1,4,14,7,11,12,9,10,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423081 : Forces 13 101 15 [1,4,0,7,11,12,9,10,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385781 : Forces 13 101 14 [1,4,0,7,11,12,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step423079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316042 : Forces 13 101 13 [1,4,0,7,11,12,9,10,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step385781
  decide +kernel

theorem step316043 : Forces 13 101 13 [1,4,0,7,11,0,9,10,3,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step222631 : Forces 13 101 12 [1,4,0,7,11,0,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316041⟩, True.intro⟩, True.intro⟩, step316042⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316044 : Forces 13 101 13 [1,4,0,7,0,11,9,10,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step316045 : Forces 13 101 13 [1,4,12,7,0,11,9,10,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step316046 : Forces 13 101 13 [1,4,0,7,12,11,9,10,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step316047 : Forces 13 101 13 [1,4,0,7,0,11,9,10,3,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step222632 : Forces 13 101 12 [1,4,0,7,0,11,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step316044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316045⟩, True.intro⟩, step316046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222633 : Forces 13 101 12 [1,4,0,7,0,0,9,10,3,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144407 : Forces 13 101 11 [1,4,0,7,0,0,9,10,3,0,6,2] [] Required := by
  refine splitGap ?_ step222629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222630⟩, True.intro⟩, step222631⟩, step222632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144408 : Forces 13 101 11 [1,4,0,7,0,0,9,0,3,10,6,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a)] ?_
  decide +kernel

theorem step83486 : Forces 13 101 10 [1,4,0,7,0,0,9,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144404⟩, True.intro⟩, step144405⟩, step144406⟩, True.intro⟩, step144407⟩, True.intro⟩, step144408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144409 : Forces 13 101 11 [1,4,0,7,0,0,0,9,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step144410 : Forces 13 101 11 [1,4,10,7,0,0,0,9,3,0,6,2] [] Required := by
  refine priced 25 [(2,p 0x19314918a4134cf18a40a51852882942),(1,p 0x32629229482689a2948),(6,p 0x79a294a)] ?_
  decide +kernel

theorem step222634 : Forces 13 101 12 [1,4,0,7,10,0,0,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step222635 : Forces 13 101 12 [1,4,11,7,10,0,0,9,3,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a4134c73143188)] ?_
  decide +kernel

theorem step385782 : Forces 13 101 14 [1,4,0,7,10,11,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385783 : Forces 13 101 14 [1,4,13,7,10,11,0,9,3,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step423082 : Forces 13 101 15 [1,4,0,7,10,11,13,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423083 : Forces 13 101 15 [1,4,14,7,10,11,13,9,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step423084 : Forces 13 101 15 [1,4,0,7,10,11,13,9,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385784 : Forces 13 101 14 [1,4,0,7,10,11,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385785 : Forces 13 101 14 [1,4,0,7,10,11,0,9,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316048 : Forces 13 101 13 [1,4,0,7,10,11,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385784⟩, True.intro⟩, True.intro⟩, step385785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222636 : Forces 13 101 12 [1,4,0,7,10,11,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316048
  decide +kernel

theorem step385786 : Forces 13 101 14 [1,4,0,7,10,0,11,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step385787 : Forces 13 101 14 [1,4,13,7,10,0,11,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step385788 : Forces 13 101 14 [1,4,0,7,10,13,11,9,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385789 : Forces 13 101 14 [1,4,0,7,10,0,11,9,3,13,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step316049 : Forces 13 101 13 [1,4,0,7,10,0,11,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385787⟩, True.intro⟩, True.intro⟩, step385788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222637 : Forces 13 101 12 [1,4,0,7,10,0,11,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316049
  decide +kernel

theorem step222638 : Forces 13 101 12 [1,4,0,7,10,0,0,9,3,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step144411 : Forces 13 101 11 [1,4,0,7,10,0,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222635⟩, True.intro⟩, True.intro⟩, step222636⟩, step222637⟩, True.intro⟩, True.intro⟩, step222638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222639 : Forces 13 101 12 [1,4,0,7,0,10,0,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385790 : Forces 13 101 14 [1,4,11,7,0,10,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385791 : Forces 13 101 14 [1,4,11,7,13,10,0,9,3,0,6,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step385792 : Forces 13 101 14 [1,4,11,7,0,10,13,9,3,0,6,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step385793 : Forces 13 101 14 [1,4,11,7,0,10,0,9,3,13,6,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step316050 : Forces 13 101 13 [1,4,11,7,0,10,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385791⟩, True.intro⟩, step385792⟩, True.intro⟩, True.intro⟩, step385793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222640 : Forces 13 101 12 [1,4,11,7,0,10,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316050
  decide +kernel

theorem step385794 : Forces 13 101 14 [1,4,0,7,11,10,0,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385795 : Forces 13 101 14 [1,4,13,7,11,10,0,9,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step423085 : Forces 13 101 15 [1,4,0,7,11,10,13,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423086 : Forces 13 101 15 [1,4,14,7,11,10,13,9,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step423087 : Forces 13 101 15 [1,4,0,7,11,10,13,9,3,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step385796 : Forces 13 101 14 [1,4,0,7,11,10,13,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385797 : Forces 13 101 14 [1,4,0,7,11,10,0,9,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step316051 : Forces 13 101 13 [1,4,0,7,11,10,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385796⟩, True.intro⟩, True.intro⟩, step385797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222641 : Forces 13 101 12 [1,4,0,7,11,10,0,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316051
  decide +kernel

theorem step385798 : Forces 13 101 14 [1,4,0,7,0,10,11,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385799 : Forces 13 101 14 [1,4,13,7,0,10,11,9,3,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step385800 : Forces 13 101 14 [1,4,0,7,13,10,11,9,3,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385801 : Forces 13 101 14 [1,4,0,7,0,10,11,9,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316052 : Forces 13 101 13 [1,4,0,7,0,10,11,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385799⟩, True.intro⟩, step385800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222642 : Forces 13 101 12 [1,4,0,7,0,10,11,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316052
  decide +kernel

theorem step222643 : Forces 13 101 12 [1,4,0,7,0,10,0,9,3,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step144412 : Forces 13 101 11 [1,4,0,7,0,10,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222640⟩, True.intro⟩, step222641⟩, True.intro⟩, step222642⟩, True.intro⟩, True.intro⟩, step222643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222644 : Forces 13 101 12 [1,4,0,7,0,0,10,9,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step222645 : Forces 13 101 12 [1,4,11,7,0,0,10,9,3,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step385802 : Forces 13 101 14 [1,4,0,7,11,0,10,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step385803 : Forces 13 101 14 [1,4,13,7,11,0,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step423088 : Forces 13 101 15 [1,4,0,7,11,13,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423089 : Forces 13 101 15 [1,4,14,7,11,13,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423090 : Forces 13 101 15 [1,4,0,7,11,13,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385804 : Forces 13 101 14 [1,4,0,7,11,13,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385805 : Forces 13 101 14 [1,4,0,7,11,0,10,9,3,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step316053 : Forces 13 101 13 [1,4,0,7,11,0,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385803⟩, True.intro⟩, True.intro⟩, step385804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222646 : Forces 13 101 12 [1,4,0,7,11,0,10,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316053
  decide +kernel

theorem step385806 : Forces 13 101 14 [1,4,0,7,0,11,10,9,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step423091 : Forces 13 101 15 [1,4,13,7,0,11,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step423092 : Forces 13 101 15 [1,4,13,7,14,11,10,9,3,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423093 : Forces 13 101 15 [1,4,13,7,0,11,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385807 : Forces 13 101 14 [1,4,13,7,0,11,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423094 : Forces 13 101 15 [1,4,0,7,13,11,10,9,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step423095 : Forces 13 101 15 [1,4,14,7,13,11,10,9,3,0,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step423096 : Forces 13 101 15 [1,4,0,7,13,11,10,9,3,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step385808 : Forces 13 101 14 [1,4,0,7,13,11,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step423094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385809 : Forces 13 101 14 [1,4,0,7,0,11,10,9,3,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step316054 : Forces 13 101 13 [1,4,0,7,0,11,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step385806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385807⟩, True.intro⟩, step385808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222647 : Forces 13 101 12 [1,4,0,7,0,11,10,9,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step316054
  decide +kernel

theorem step222648 : Forces 13 101 12 [1,4,0,7,0,0,10,9,3,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step144413 : Forces 13 101 11 [1,4,0,7,0,0,10,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step222644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222645⟩, True.intro⟩, step222646⟩, step222647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144414 : Forces 13 101 11 [1,4,0,7,0,0,0,9,3,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step83487 : Forces 13 101 10 [1,4,0,7,0,0,0,9,3,0,6,2] [] Required := by
  refine splitGap ?_ step144409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144410⟩, True.intro⟩, step144411⟩, step144412⟩, step144413⟩, True.intro⟩, True.intro⟩, step144414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83488 : Forces 13 101 10 [1,4,0,7,0,0,0,0,3,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step40091 : Forces 13 101 9 [1,4,0,7,0,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step83482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83483⟩, True.intro⟩, step83484⟩, step83485⟩, step83486⟩, step83487⟩, True.intro⟩, step83488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18046 : Forces 13 101 8 [1,4,0,7,0,0,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40091
  decide +kernel

theorem step83489 : Forces 13 101 10 [1,4,0,0,7,0,0,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step144415 : Forces 13 101 11 [1,4,9,0,7,0,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step144416 : Forces 13 101 11 [1,4,9,10,7,0,0,0,3,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step222649 : Forces 13 101 12 [1,4,9,0,7,10,0,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step222650 : Forces 13 101 12 [1,4,9,11,7,10,0,0,3,0,6,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step316055 : Forces 13 101 13 [1,4,9,0,7,10,11,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316056 : Forces 13 101 13 [1,4,9,12,7,10,11,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step447906 : Forces 13 101 17 [1,4,9,0,7,10,11,12,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447907 : Forces 13 101 17 [1,4,9,16,7,10,11,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step450763 : Forces 13 101 19 [1,4,9,0,7,10,11,12,3,16,6,2] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450764 : Forces 13 101 19 [1,4,9,18,7,10,11,12,3,16,6,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step450146 : Forces 13 101 18 [1,4,9,0,7,10,11,12,3,16,6,2] [] Required := by
  refine splitGap ?_ step450763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447908 : Forces 13 101 17 [1,4,9,0,7,10,11,12,3,16,6,2] [] Required := by
  refine advance 4 6 ?_ step450146
  decide +kernel

theorem step440613 : Forces 13 101 16 [1,4,9,0,7,10,11,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step447906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423097 : Forces 13 101 15 [1,4,9,0,7,10,11,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440613
  decide +kernel

theorem step385810 : Forces 13 101 14 [1,4,9,0,7,10,11,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423097
  decide +kernel

theorem step316057 : Forces 13 101 13 [1,4,9,0,7,10,11,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385810
  decide +kernel

theorem step316058 : Forces 13 101 13 [1,4,9,0,7,10,11,0,3,12,6,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step222651 : Forces 13 101 12 [1,4,9,0,7,10,11,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316057⟩, True.intro⟩, step316058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222652 : Forces 13 101 12 [1,4,9,0,7,10,0,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222653 : Forces 13 101 12 [1,4,9,0,7,10,0,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step144417 : Forces 13 101 11 [1,4,9,0,7,10,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222650⟩, True.intro⟩, True.intro⟩, step222651⟩, step222652⟩, True.intro⟩, step222653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222654 : Forces 13 101 12 [1,4,9,0,7,0,10,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step222655 : Forces 13 101 12 [1,4,9,11,7,0,10,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step316059 : Forces 13 101 13 [1,4,9,0,7,11,10,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step316060 : Forces 13 101 13 [1,4,9,12,7,11,10,0,3,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step447909 : Forces 13 101 17 [1,4,9,0,7,11,10,12,3,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447910 : Forces 13 101 17 [1,4,9,16,7,11,10,12,3,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step447911 : Forces 13 101 17 [1,4,9,0,7,11,10,12,3,16,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step440614 : Forces 13 101 16 [1,4,9,0,7,11,10,12,3,0,6,2] [] Required := by
  refine splitGap ?_ step447909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423098 : Forces 13 101 15 [1,4,9,0,7,11,10,12,3,0,6,2] [] Required := by
  refine advance 7 9 ?_ step440614
  decide +kernel

theorem step385811 : Forces 13 101 14 [1,4,9,0,7,11,10,12,3,0,6,2] [] Required := by
  refine advance 0 3 ?_ step423098
  decide +kernel

theorem step316061 : Forces 13 101 13 [1,4,9,0,7,11,10,12,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step385811
  decide +kernel

theorem step316062 : Forces 13 101 13 [1,4,9,0,7,11,10,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step222656 : Forces 13 101 12 [1,4,9,0,7,11,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316061⟩, True.intro⟩, step316062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222657 : Forces 13 101 12 [1,4,9,0,7,0,10,11,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step222658 : Forces 13 101 12 [1,4,9,0,7,0,10,0,3,11,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step144418 : Forces 13 101 11 [1,4,9,0,7,0,10,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step222654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step222655⟩, True.intro⟩, step222656⟩, True.intro⟩, step222657⟩, True.intro⟩, step222658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144419 : Forces 13 101 11 [1,4,9,0,7,0,0,10,3,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144420 : Forces 13 101 11 [1,4,9,0,7,0,0,0,3,10,6,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83490 : Forces 13 101 10 [1,4,9,0,7,0,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144416⟩, True.intro⟩, step144417⟩, step144418⟩, step144419⟩, True.intro⟩, step144420⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
