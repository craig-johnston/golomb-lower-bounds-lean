import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31856 : Forces 13 101 9 [1,3,0,5,0,0,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step31857 : Forces 13 101 9 [1,3,8,5,0,0,0,0,6,0,7,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step123596 : Forces 13 101 11 [1,3,0,5,8,0,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step123597 : Forces 13 101 11 [1,3,10,5,8,0,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step197270 : Forces 13 101 12 [1,3,0,5,8,10,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197271 : Forces 13 101 12 [1,3,11,5,8,10,0,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step286710 : Forces 13 101 13 [1,3,0,5,8,10,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286711 : Forces 13 101 13 [1,3,12,5,8,10,11,0,6,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step286712 : Forces 13 101 13 [1,3,0,5,8,10,11,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step286713 : Forces 13 101 13 [1,3,0,5,8,10,11,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step197272 : Forces 13 101 12 [1,3,0,5,8,10,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step286710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286712⟩, True.intro⟩, step286713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286714 : Forces 13 101 13 [1,3,0,5,8,10,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286715 : Forces 13 101 13 [1,3,12,5,8,10,0,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286716 : Forces 13 101 13 [1,3,0,5,8,10,12,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step286717 : Forces 13 101 13 [1,3,0,5,8,10,0,11,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step197273 : Forces 13 101 12 [1,3,0,5,8,10,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step286714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286716⟩, True.intro⟩, True.intro⟩, step286717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197274 : Forces 13 101 12 [1,3,0,5,8,10,0,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step123598 : Forces 13 101 11 [1,3,0,5,8,10,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step197270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197272⟩, step197273⟩, True.intro⟩, step197274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197275 : Forces 13 101 12 [1,3,0,5,8,0,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197276 : Forces 13 101 12 [1,3,11,5,8,0,10,0,6,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step286718 : Forces 13 101 13 [1,3,0,5,8,11,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286719 : Forces 13 101 13 [1,3,12,5,8,11,10,0,6,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step413157 : Forces 13 101 15 [1,3,0,5,8,11,10,12,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413158 : Forces 13 101 15 [1,3,14,5,8,11,10,12,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step413159 : Forces 13 101 15 [1,3,0,5,8,11,10,12,6,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step367089 : Forces 13 101 14 [1,3,0,5,8,11,10,12,6,0,7,2] [] Required := by
  refine splitGap ?_ step413157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286720 : Forces 13 101 13 [1,3,0,5,8,11,10,12,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step367089
  decide +kernel

theorem step286721 : Forces 13 101 13 [1,3,0,5,8,11,10,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step197277 : Forces 13 101 12 [1,3,0,5,8,11,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step286718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286720⟩, True.intro⟩, step286721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286722 : Forces 13 101 13 [1,3,0,5,8,0,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286723 : Forces 13 101 13 [1,3,12,5,8,0,10,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step413160 : Forces 13 101 15 [1,3,0,5,8,12,10,11,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413161 : Forces 13 101 15 [1,3,14,5,8,12,10,11,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step413162 : Forces 13 101 15 [1,3,0,5,8,12,10,11,6,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step367090 : Forces 13 101 14 [1,3,0,5,8,12,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step413160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286724 : Forces 13 101 13 [1,3,0,5,8,12,10,11,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step367090
  decide +kernel

theorem step286725 : Forces 13 101 13 [1,3,0,5,8,0,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step197278 : Forces 13 101 12 [1,3,0,5,8,0,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step286722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286723⟩, True.intro⟩, True.intro⟩, step286724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286726 : Forces 13 101 13 [1,3,0,5,8,0,10,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286727 : Forces 13 101 13 [1,3,12,5,8,0,10,0,6,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286728 : Forces 13 101 13 [1,3,0,5,8,12,10,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step286729 : Forces 13 101 13 [1,3,0,5,8,0,10,12,6,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step197279 : Forces 13 101 12 [1,3,0,5,8,0,10,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step286726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286727⟩, True.intro⟩, True.intro⟩, step286728⟩, True.intro⟩, step286729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123599 : Forces 13 101 11 [1,3,0,5,8,0,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step197275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197276⟩, True.intro⟩, True.intro⟩, step197277⟩, True.intro⟩, step197278⟩, True.intro⟩, step197279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197280 : Forces 13 101 12 [1,3,0,5,8,0,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197281 : Forces 13 101 12 [1,3,11,5,8,0,0,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step286730 : Forces 13 101 13 [1,3,0,5,8,11,0,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286731 : Forces 13 101 13 [1,3,12,5,8,11,0,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step413163 : Forces 13 101 15 [1,3,0,5,8,11,12,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413164 : Forces 13 101 15 [1,3,14,5,8,11,12,10,6,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step413165 : Forces 13 101 15 [1,3,0,5,8,11,12,10,6,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step367091 : Forces 13 101 14 [1,3,0,5,8,11,12,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step413163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286732 : Forces 13 101 13 [1,3,0,5,8,11,12,10,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step367091
  decide +kernel

theorem step286733 : Forces 13 101 13 [1,3,0,5,8,11,0,10,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step197282 : Forces 13 101 12 [1,3,0,5,8,11,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step286730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286732⟩, True.intro⟩, True.intro⟩, step286733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286734 : Forces 13 101 13 [1,3,0,5,8,0,11,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286735 : Forces 13 101 13 [1,3,12,5,8,0,11,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step413166 : Forces 13 101 15 [1,3,0,5,8,12,11,10,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413167 : Forces 13 101 15 [1,3,14,5,8,12,11,10,6,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step413168 : Forces 13 101 15 [1,3,0,5,8,12,11,10,6,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step367092 : Forces 13 101 14 [1,3,0,5,8,12,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step413166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286736 : Forces 13 101 13 [1,3,0,5,8,12,11,10,6,0,7,2] [] Required := by
  refine advance 3 5 ?_ step367092
  decide +kernel

theorem step286737 : Forces 13 101 13 [1,3,0,5,8,0,11,10,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step197283 : Forces 13 101 12 [1,3,0,5,8,0,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step286734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286735⟩, True.intro⟩, True.intro⟩, step286736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286738 : Forces 13 101 13 [1,3,0,5,8,0,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step286739 : Forces 13 101 13 [1,3,12,5,8,0,0,10,6,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286740 : Forces 13 101 13 [1,3,0,5,8,12,0,10,6,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step286741 : Forces 13 101 13 [1,3,0,5,8,0,12,10,6,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step197284 : Forces 13 101 12 [1,3,0,5,8,0,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step286738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286739⟩, True.intro⟩, True.intro⟩, step286740⟩, step286741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123600 : Forces 13 101 11 [1,3,0,5,8,0,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step197280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197281⟩, True.intro⟩, True.intro⟩, step197282⟩, step197283⟩, True.intro⟩, True.intro⟩, step197284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197285 : Forces 13 101 12 [1,3,0,5,8,0,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step197286 : Forces 13 101 12 [1,3,11,5,8,0,0,0,6,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197287 : Forces 13 101 12 [1,3,0,5,8,11,0,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step286742 : Forces 13 101 13 [1,3,0,5,8,0,11,0,6,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286743 : Forces 13 101 13 [1,3,12,5,8,0,11,0,6,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step286744 : Forces 13 101 13 [1,3,0,5,8,12,11,0,6,10,7,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step286745 : Forces 13 101 13 [1,3,0,5,8,0,11,12,6,10,7,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step197288 : Forces 13 101 12 [1,3,0,5,8,0,11,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step286742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286743⟩, True.intro⟩, True.intro⟩, step286744⟩, True.intro⟩, step286745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197289 : Forces 13 101 12 [1,3,0,5,8,0,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123601 : Forces 13 101 11 [1,3,0,5,8,0,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step197285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197286⟩, True.intro⟩, True.intro⟩, step197287⟩, step197288⟩, step197289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67609 : Forces 13 101 10 [1,3,0,5,8,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step123596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123597⟩, True.intro⟩, True.intro⟩, step123598⟩, step123599⟩, step123600⟩, True.intro⟩, step123601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31858 : Forces 13 101 9 [1,3,0,5,8,0,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67609
  decide +kernel

theorem step123602 : Forces 13 101 11 [1,3,0,5,0,8,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step123603 : Forces 13 101 11 [1,3,10,5,0,8,0,0,6,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x2e52924d11ce61a2948)] ?_
  decide +kernel

theorem step197290 : Forces 13 101 12 [1,3,0,5,10,8,0,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197291 : Forces 13 101 12 [1,3,11,5,10,8,0,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step286746 : Forces 13 101 13 [1,3,0,5,10,8,11,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286747 : Forces 13 101 13 [1,3,12,5,10,8,11,0,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step286748 : Forces 13 101 13 [1,3,0,5,10,8,11,12,6,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step286749 : Forces 13 101 13 [1,3,0,5,10,8,11,0,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step197292 : Forces 13 101 12 [1,3,0,5,10,8,11,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step286746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286748⟩, True.intro⟩, step286749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286750 : Forces 13 101 13 [1,3,0,5,10,8,0,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286751 : Forces 13 101 13 [1,3,12,5,10,8,0,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286752 : Forces 13 101 13 [1,3,0,5,10,8,12,11,6,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step286753 : Forces 13 101 13 [1,3,0,5,10,8,0,11,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step197293 : Forces 13 101 12 [1,3,0,5,10,8,0,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step286750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286752⟩, True.intro⟩, True.intro⟩, step286753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197294 : Forces 13 101 12 [1,3,0,5,10,8,0,0,6,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step123604 : Forces 13 101 11 [1,3,0,5,10,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step197290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197292⟩, step197293⟩, True.intro⟩, step197294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197295 : Forces 13 101 12 [1,3,0,5,0,8,10,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step286754 : Forces 13 101 13 [1,3,11,5,0,8,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step286755 : Forces 13 101 13 [1,3,11,5,12,8,10,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 6 20 ?_
  decide +kernel

theorem step286756 : Forces 13 101 13 [1,3,11,5,0,8,10,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286757 : Forces 13 101 13 [1,3,11,5,0,8,10,0,6,12,7,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step197296 : Forces 13 101 12 [1,3,11,5,0,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step286754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286755⟩, True.intro⟩, True.intro⟩, step286756⟩, True.intro⟩, step286757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286758 : Forces 13 101 13 [1,3,0,5,11,8,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286759 : Forces 13 101 13 [1,3,12,5,11,8,10,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step286760 : Forces 13 101 13 [1,3,0,5,11,8,10,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286761 : Forces 13 101 13 [1,3,0,5,11,8,10,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step197297 : Forces 13 101 12 [1,3,0,5,11,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step286758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286760⟩, True.intro⟩, step286761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286762 : Forces 13 101 13 [1,3,0,5,0,8,10,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286763 : Forces 13 101 13 [1,3,12,5,0,8,10,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286764 : Forces 13 101 13 [1,3,0,5,12,8,10,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step286765 : Forces 13 101 13 [1,3,0,5,0,8,10,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step197298 : Forces 13 101 12 [1,3,0,5,0,8,10,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step286762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286763⟩, True.intro⟩, step286764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197299 : Forces 13 101 12 [1,3,0,5,0,8,10,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step123605 : Forces 13 101 11 [1,3,0,5,0,8,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step197295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197296⟩, True.intro⟩, step197297⟩, True.intro⟩, True.intro⟩, step197298⟩, True.intro⟩, step197299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197300 : Forces 13 101 12 [1,3,0,5,0,8,0,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197301 : Forces 13 101 12 [1,3,11,5,0,8,0,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step197302 : Forces 13 101 12 [1,3,0,5,11,8,0,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step286766 : Forces 13 101 13 [1,3,0,5,0,8,11,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286767 : Forces 13 101 13 [1,3,12,5,0,8,11,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step367093 : Forces 13 101 14 [1,3,0,5,12,8,11,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367094 : Forces 13 101 14 [1,3,13,5,12,8,11,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367095 : Forces 13 101 14 [1,3,0,5,12,8,11,10,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step286768 : Forces 13 101 13 [1,3,0,5,12,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step367093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286769 : Forces 13 101 13 [1,3,0,5,0,8,11,10,6,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step197303 : Forces 13 101 12 [1,3,0,5,0,8,11,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step286766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286767⟩, True.intro⟩, step286768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286770 : Forces 13 101 13 [1,3,0,5,0,8,0,10,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step286771 : Forces 13 101 13 [1,3,12,5,0,8,0,10,6,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286772 : Forces 13 101 13 [1,3,0,5,12,8,0,10,6,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step286773 : Forces 13 101 13 [1,3,0,5,0,8,12,10,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step197304 : Forces 13 101 12 [1,3,0,5,0,8,0,10,6,11,7,2] [] Required := by
  refine splitGap ?_ step286770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286771⟩, True.intro⟩, step286772⟩, True.intro⟩, step286773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123606 : Forces 13 101 11 [1,3,0,5,0,8,0,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step197300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197301⟩, True.intro⟩, step197302⟩, True.intro⟩, step197303⟩, True.intro⟩, True.intro⟩, step197304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197305 : Forces 13 101 12 [1,3,0,5,0,8,0,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197306 : Forces 13 101 12 [1,3,11,5,0,8,0,0,6,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197307 : Forces 13 101 12 [1,3,0,5,11,8,0,0,6,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step197308 : Forces 13 101 12 [1,3,0,5,0,8,11,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step197309 : Forces 13 101 12 [1,3,0,5,0,8,0,11,6,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step123607 : Forces 13 101 11 [1,3,0,5,0,8,0,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step197305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197306⟩, True.intro⟩, step197307⟩, True.intro⟩, step197308⟩, step197309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67610 : Forces 13 101 10 [1,3,0,5,0,8,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step123602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123603⟩, True.intro⟩, step123604⟩, True.intro⟩, step123605⟩, step123606⟩, True.intro⟩, step123607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31859 : Forces 13 101 9 [1,3,0,5,0,8,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67610
  decide +kernel

theorem step123608 : Forces 13 101 11 [1,3,0,5,0,0,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step123609 : Forces 13 101 11 [1,3,10,5,0,0,8,0,6,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0x1931492a4a0e44f18a40a51852882942),(1250,p 0x2e52924c841c7962948),(417,p 0x52944c841c6962948)] ?_
  decide +kernel

theorem step197310 : Forces 13 101 12 [1,3,0,5,10,0,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197311 : Forces 13 101 12 [1,3,11,5,10,0,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step286774 : Forces 13 101 13 [1,3,0,5,10,11,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286775 : Forces 13 101 13 [1,3,12,5,10,11,8,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step286776 : Forces 13 101 13 [1,3,0,5,10,11,8,12,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step286777 : Forces 13 101 13 [1,3,0,5,10,11,8,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step197312 : Forces 13 101 12 [1,3,0,5,10,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step286774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286776⟩, True.intro⟩, step286777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286778 : Forces 13 101 13 [1,3,0,5,10,0,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286779 : Forces 13 101 13 [1,3,12,5,10,0,8,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step367096 : Forces 13 101 14 [1,3,0,5,10,12,8,11,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367097 : Forces 13 101 14 [1,3,13,5,10,12,8,11,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step367098 : Forces 13 101 14 [1,3,0,5,10,12,8,11,6,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step286780 : Forces 13 101 13 [1,3,0,5,10,12,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step367096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286781 : Forces 13 101 13 [1,3,0,5,10,0,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step197313 : Forces 13 101 12 [1,3,0,5,10,0,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step286778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286779⟩, True.intro⟩, True.intro⟩, step286780⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286782 : Forces 13 101 13 [1,3,0,5,10,0,8,0,6,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286783 : Forces 13 101 13 [1,3,12,5,10,0,8,0,6,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step286784 : Forces 13 101 13 [1,3,0,5,10,12,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step286785 : Forces 13 101 13 [1,3,0,5,10,0,8,12,6,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step197314 : Forces 13 101 12 [1,3,0,5,10,0,8,0,6,11,7,2] [] Required := by
  refine splitGap ?_ step286782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286783⟩, True.intro⟩, True.intro⟩, step286784⟩, True.intro⟩, step286785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123610 : Forces 13 101 11 [1,3,0,5,10,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step197310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197311⟩, True.intro⟩, True.intro⟩, step197312⟩, True.intro⟩, step197313⟩, True.intro⟩, step197314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197315 : Forces 13 101 12 [1,3,0,5,0,10,8,0,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step197316 : Forces 13 101 12 [1,3,11,5,0,10,8,0,6,0,7,2] [] Required := by
  refine priced 10002 [(667,p 0xc98a495250712830f1ca40a51852882942),(1333,p 0xc94a49325071a2948)] ?_
  decide +kernel

theorem step286786 : Forces 13 101 13 [1,3,0,5,11,10,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step286787 : Forces 13 101 13 [1,3,12,5,11,10,8,0,6,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step286788 : Forces 13 101 13 [1,3,0,5,11,10,8,12,6,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step286789 : Forces 13 101 13 [1,3,0,5,11,10,8,0,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step197317 : Forces 13 101 12 [1,3,0,5,11,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step286786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286788⟩, True.intro⟩, step286789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286790 : Forces 13 101 13 [1,3,0,5,0,10,8,11,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286791 : Forces 13 101 13 [1,3,12,5,0,10,8,11,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step286792 : Forces 13 101 13 [1,3,0,5,12,10,8,11,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step286793 : Forces 13 101 13 [1,3,0,5,0,10,8,11,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step197318 : Forces 13 101 12 [1,3,0,5,0,10,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step286790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286791⟩, True.intro⟩, step286792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197319 : Forces 13 101 12 [1,3,0,5,0,10,8,0,6,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step123611 : Forces 13 101 11 [1,3,0,5,0,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step197315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197316⟩, True.intro⟩, step197317⟩, True.intro⟩, True.intro⟩, step197318⟩, True.intro⟩, step197319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197320 : Forces 13 101 12 [1,3,0,5,0,0,8,10,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197321 : Forces 13 101 12 [1,3,11,5,0,0,8,10,6,0,7,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step197322 : Forces 13 101 12 [1,3,0,5,11,0,8,10,6,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step286794 : Forces 13 101 13 [1,3,0,5,0,11,8,10,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286795 : Forces 13 101 13 [1,3,12,5,0,11,8,10,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step367099 : Forces 13 101 14 [1,3,0,5,12,11,8,10,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367100 : Forces 13 101 14 [1,3,13,5,12,11,8,10,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367101 : Forces 13 101 14 [1,3,0,5,12,11,8,10,6,13,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step286796 : Forces 13 101 13 [1,3,0,5,12,11,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step367099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286797 : Forces 13 101 13 [1,3,0,5,0,11,8,10,6,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step197323 : Forces 13 101 12 [1,3,0,5,0,11,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step286794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286795⟩, True.intro⟩, step286796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197324 : Forces 13 101 12 [1,3,0,5,0,0,8,10,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step123612 : Forces 13 101 11 [1,3,0,5,0,0,8,10,6,0,7,2] [] Required := by
  refine splitGap ?_ step197320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197321⟩, True.intro⟩, step197322⟩, step197323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197325 : Forces 13 101 12 [1,3,0,5,0,0,8,0,6,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197326 : Forces 13 101 12 [1,3,11,5,0,0,8,0,6,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step197327 : Forces 13 101 12 [1,3,0,5,11,0,8,0,6,10,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step197328 : Forces 13 101 12 [1,3,0,5,0,11,8,0,6,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step197329 : Forces 13 101 12 [1,3,0,5,0,0,8,11,6,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step123613 : Forces 13 101 11 [1,3,0,5,0,0,8,0,6,10,7,2] [] Required := by
  refine splitGap ?_ step197325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197326⟩, True.intro⟩, step197327⟩, step197328⟩, True.intro⟩, step197329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67611 : Forces 13 101 10 [1,3,0,5,0,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step123608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123609⟩, True.intro⟩, step123610⟩, step123611⟩, True.intro⟩, step123612⟩, True.intro⟩, step123613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31860 : Forces 13 101 9 [1,3,0,5,0,0,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67611
  decide +kernel

theorem step123614 : Forces 13 101 11 [1,3,0,5,0,0,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step123615 : Forces 13 101 11 [1,3,10,5,0,0,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step197330 : Forces 13 101 12 [1,3,0,5,10,0,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197331 : Forces 13 101 12 [1,3,11,5,10,0,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step286798 : Forces 13 101 13 [1,3,0,5,10,11,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286799 : Forces 13 101 13 [1,3,12,5,10,11,0,8,6,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step286800 : Forces 13 101 13 [1,3,0,5,10,11,12,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step286801 : Forces 13 101 13 [1,3,0,5,10,11,0,8,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step197332 : Forces 13 101 12 [1,3,0,5,10,11,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step286798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286800⟩, True.intro⟩, True.intro⟩, step286801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286802 : Forces 13 101 13 [1,3,0,5,10,0,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286803 : Forces 13 101 13 [1,3,12,5,10,0,11,8,6,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step367102 : Forces 13 101 14 [1,3,0,5,10,12,11,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367103 : Forces 13 101 14 [1,3,13,5,10,12,11,8,6,0,7,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step367104 : Forces 13 101 14 [1,3,0,5,10,12,11,8,6,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step286804 : Forces 13 101 13 [1,3,0,5,10,12,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step367102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286805 : Forces 13 101 13 [1,3,0,5,10,0,11,8,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step197333 : Forces 13 101 12 [1,3,0,5,10,0,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step286802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286803⟩, True.intro⟩, True.intro⟩, step286804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197334 : Forces 13 101 12 [1,3,0,5,10,0,0,8,6,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x154c731439882c518828c2)] ?_
  decide +kernel

theorem step123616 : Forces 13 101 11 [1,3,0,5,10,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step197330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197331⟩, True.intro⟩, True.intro⟩, step197332⟩, step197333⟩, True.intro⟩, True.intro⟩, step197334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197335 : Forces 13 101 12 [1,3,0,5,0,10,0,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197336 : Forces 13 101 12 [1,3,11,5,0,10,0,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step286806 : Forces 13 101 13 [1,3,0,5,11,10,0,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step286807 : Forces 13 101 13 [1,3,12,5,11,10,0,8,6,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step286808 : Forces 13 101 13 [1,3,0,5,11,10,12,8,6,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step286809 : Forces 13 101 13 [1,3,0,5,11,10,0,8,6,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step197337 : Forces 13 101 12 [1,3,0,5,11,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step286806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286808⟩, True.intro⟩, True.intro⟩, step286809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286810 : Forces 13 101 13 [1,3,0,5,0,10,11,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286811 : Forces 13 101 13 [1,3,12,5,0,10,11,8,6,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step367105 : Forces 13 101 14 [1,3,0,5,12,10,11,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367106 : Forces 13 101 14 [1,3,13,5,12,10,11,8,6,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step367107 : Forces 13 101 14 [1,3,0,5,12,10,11,8,6,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step286812 : Forces 13 101 13 [1,3,0,5,12,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step367105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286813 : Forces 13 101 13 [1,3,0,5,0,10,11,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step197338 : Forces 13 101 12 [1,3,0,5,0,10,11,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step286810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286811⟩, True.intro⟩, step286812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197339 : Forces 13 101 12 [1,3,0,5,0,10,0,8,6,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step123617 : Forces 13 101 11 [1,3,0,5,0,10,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step197335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197336⟩, True.intro⟩, step197337⟩, True.intro⟩, step197338⟩, True.intro⟩, True.intro⟩, step197339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197340 : Forces 13 101 12 [1,3,0,5,0,0,10,8,6,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step197341 : Forces 13 101 12 [1,3,11,5,0,0,10,8,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step286814 : Forces 13 101 13 [1,3,0,5,11,0,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step286815 : Forces 13 101 13 [1,3,12,5,11,0,10,8,6,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step367108 : Forces 13 101 14 [1,3,0,5,11,12,10,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367109 : Forces 13 101 14 [1,3,13,5,11,12,10,8,6,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step367110 : Forces 13 101 14 [1,3,0,5,11,12,10,8,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step286816 : Forces 13 101 13 [1,3,0,5,11,12,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step367108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286817 : Forces 13 101 13 [1,3,0,5,11,0,10,8,6,12,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step197342 : Forces 13 101 12 [1,3,0,5,11,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step286814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286815⟩, True.intro⟩, True.intro⟩, step286816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286818 : Forces 13 101 13 [1,3,0,5,0,11,10,8,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step286819 : Forces 13 101 13 [1,3,12,5,0,11,10,8,6,0,7,2] [] Required := by
  refine collision 0 4 5 7 21 ?_
  decide +kernel

theorem step367111 : Forces 13 101 14 [1,3,0,5,12,11,10,8,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step367112 : Forces 13 101 14 [1,3,13,5,12,11,10,8,6,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step367113 : Forces 13 101 14 [1,3,0,5,12,11,10,8,6,13,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step286820 : Forces 13 101 13 [1,3,0,5,12,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step367111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286821 : Forces 13 101 13 [1,3,0,5,0,11,10,8,6,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step197343 : Forces 13 101 12 [1,3,0,5,0,11,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step286818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286819⟩, True.intro⟩, step286820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step286821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197344 : Forces 13 101 12 [1,3,0,5,0,0,10,8,6,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step123618 : Forces 13 101 11 [1,3,0,5,0,0,10,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step197340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197341⟩, True.intro⟩, step197342⟩, step197343⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123619 : Forces 13 101 11 [1,3,0,5,0,0,0,8,6,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step67612 : Forces 13 101 10 [1,3,0,5,0,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step123614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123615⟩, True.intro⟩, step123616⟩, step123617⟩, step123618⟩, True.intro⟩, True.intro⟩, step123619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31861 : Forces 13 101 9 [1,3,0,5,0,0,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67612
  decide +kernel

theorem step123620 : Forces 13 101 11 [1,3,0,5,0,0,0,0,6,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xca69a239482c518828c2),(1,p 0x9a689e314824418820c2),(1,p 0x9a279a29481c318818c2)] ?_
  decide +kernel

theorem step123621 : Forces 13 101 11 [1,3,10,5,0,0,0,0,6,8,7,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123622 : Forces 13 101 11 [1,3,0,5,10,0,0,0,6,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step197345 : Forces 13 101 12 [1,3,0,5,0,10,0,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step197346 : Forces 13 101 12 [1,3,11,5,0,10,0,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step197347 : Forces 13 101 12 [1,3,0,5,11,10,0,0,6,8,7,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step197348 : Forces 13 101 12 [1,3,0,5,0,10,11,0,6,8,7,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step197349 : Forces 13 101 12 [1,3,0,5,0,10,0,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step123623 : Forces 13 101 11 [1,3,0,5,0,10,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step197345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197346⟩, True.intro⟩, step197347⟩, True.intro⟩, step197348⟩, step197349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197350 : Forces 13 101 12 [1,3,0,5,0,0,10,0,6,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step197351 : Forces 13 101 12 [1,3,11,5,0,0,10,0,6,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step286822 : Forces 13 101 13 [1,3,0,5,11,0,10,0,6,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step286823 : Forces 13 101 13 [1,3,12,5,11,0,10,0,6,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step286824 : Forces 13 101 13 [1,3,0,5,11,12,10,0,6,8,7,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step286825 : Forces 13 101 13 [1,3,0,5,11,0,10,12,6,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step197352 : Forces 13 101 12 [1,3,0,5,11,0,10,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step286822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step286823⟩, True.intro⟩, True.intro⟩, step286824⟩, True.intro⟩, step286825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197353 : Forces 13 101 12 [1,3,0,5,0,11,10,0,6,8,7,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step197354 : Forces 13 101 12 [1,3,0,5,0,0,10,11,6,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step123624 : Forces 13 101 11 [1,3,0,5,0,0,10,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step197350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197351⟩, True.intro⟩, step197352⟩, step197353⟩, True.intro⟩, step197354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123625 : Forces 13 101 11 [1,3,0,5,0,0,0,10,6,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step67613 : Forces 13 101 10 [1,3,0,5,0,0,0,0,6,8,7,2] [] Required := by
  refine splitGap ?_ step123620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123621⟩, True.intro⟩, step123622⟩, step123623⟩, step123624⟩, step123625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31862 : Forces 13 101 9 [1,3,0,5,0,0,0,0,6,8,7,2] [] Required := by
  refine advance 10 12 ?_ step67613
  decide +kernel

theorem step14370 : Forces 13 101 8 [1,3,0,5,0,0,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step31856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31857⟩, True.intro⟩, step31858⟩, step31859⟩, step31860⟩, step31861⟩, True.intro⟩, step31862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14371 : Forces 13 101 8 [1,3,0,5,0,0,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step14372 : Forces 13 101 8 [1,3,7,5,0,0,0,0,0,6,0,2] [] Required := by
  refine priced 9999 [(251,p 0xc98b5196554d118a40c51862882942),(171,p 0xc98b5196534d118a40c51862882942),(251,p 0xc98b51955344f14a40a51852882942),(164,p 0x64c5a8ca69a278a520528c2944),(178,p 0x19316a2a9a689e2948),(105,p 0x19316a2a9a289a2948),(171,p 0x64c5a8aa68a2314a),(181,p 0x64c5a8aa689e314a),(101,p 0x64c5a89a689e314a),(4,p 0x64c5a89a289e314a),(177,p 0x64b5a89a289e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

end Pure13L101
