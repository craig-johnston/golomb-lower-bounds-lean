import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89968 : Forces 13 101 10 [1,6,0,0,8,0,0,0,4,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step152925 : Forces 13 101 11 [1,6,9,0,8,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step233901 : Forces 13 101 12 [1,6,9,10,8,0,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step233902 : Forces 13 101 12 [1,6,9,10,8,11,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step329106 : Forces 13 101 13 [1,6,9,10,8,0,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step394594 : Forces 13 101 14 [1,6,9,10,8,12,11,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step428430 : Forces 13 101 15 [1,6,9,10,8,12,11,13,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step428431 : Forces 13 101 15 [1,6,9,10,8,12,11,13,4,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step394595 : Forces 13 101 14 [1,6,9,10,8,12,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step428430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394596 : Forces 13 101 14 [1,6,9,10,8,12,11,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step329107 : Forces 13 101 13 [1,6,9,10,8,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394595⟩, True.intro⟩, step394596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329108 : Forces 13 101 13 [1,6,9,10,8,0,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329109 : Forces 13 101 13 [1,6,9,10,8,0,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233903 : Forces 13 101 12 [1,6,9,10,8,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329107⟩, True.intro⟩, step329108⟩, True.intro⟩, step329109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233904 : Forces 13 101 12 [1,6,9,10,8,0,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233905 : Forces 13 101 12 [1,6,9,10,8,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152926 : Forces 13 101 11 [1,6,9,10,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233902⟩, step233903⟩, step233904⟩, True.intro⟩, step233905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233906 : Forces 13 101 12 [1,6,9,0,8,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step329110 : Forces 13 101 13 [1,6,9,11,8,10,0,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step394597 : Forces 13 101 14 [1,6,9,11,8,10,12,0,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step394598 : Forces 13 101 14 [1,6,9,11,8,10,12,13,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step394599 : Forces 13 101 14 [1,6,9,11,8,10,12,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step329111 : Forces 13 101 13 [1,6,9,11,8,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step394597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394598⟩, True.intro⟩, step394599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329112 : Forces 13 101 13 [1,6,9,11,8,10,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329113 : Forces 13 101 13 [1,6,9,11,8,10,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233907 : Forces 13 101 12 [1,6,9,11,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329111⟩, step329112⟩, True.intro⟩, step329113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329114 : Forces 13 101 13 [1,6,9,0,8,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329115 : Forces 13 101 13 [1,6,9,12,8,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step329116 : Forces 13 101 13 [1,6,9,0,8,10,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329117 : Forces 13 101 13 [1,6,9,0,8,10,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233908 : Forces 13 101 12 [1,6,9,0,8,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329116⟩, True.intro⟩, step329117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233909 : Forces 13 101 12 [1,6,9,0,8,10,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233910 : Forces 13 101 12 [1,6,9,0,8,10,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152927 : Forces 13 101 11 [1,6,9,0,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233907⟩, True.intro⟩, True.intro⟩, step233908⟩, step233909⟩, True.intro⟩, step233910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233911 : Forces 13 101 12 [1,6,9,0,8,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step329118 : Forces 13 101 13 [1,6,9,11,8,0,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329119 : Forces 13 101 13 [1,6,9,11,8,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step329120 : Forces 13 101 13 [1,6,9,11,8,0,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329121 : Forces 13 101 13 [1,6,9,11,8,0,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233912 : Forces 13 101 12 [1,6,9,11,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329119⟩, True.intro⟩, step329120⟩, True.intro⟩, step329121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329122 : Forces 13 101 13 [1,6,9,0,8,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329123 : Forces 13 101 13 [1,6,9,12,8,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step329124 : Forces 13 101 13 [1,6,9,0,8,11,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step329125 : Forces 13 101 13 [1,6,9,0,8,11,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233913 : Forces 13 101 12 [1,6,9,0,8,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329124⟩, True.intro⟩, step329125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233914 : Forces 13 101 12 [1,6,9,0,8,0,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step233915 : Forces 13 101 12 [1,6,9,0,8,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152928 : Forces 13 101 11 [1,6,9,0,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233912⟩, True.intro⟩, step233913⟩, True.intro⟩, step233914⟩, True.intro⟩, step233915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233916 : Forces 13 101 12 [1,6,9,0,8,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step329126 : Forces 13 101 13 [1,6,9,11,8,0,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step329127 : Forces 13 101 13 [1,6,9,11,8,12,0,10,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step329128 : Forces 13 101 13 [1,6,9,11,8,0,12,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step329129 : Forces 13 101 13 [1,6,9,11,8,0,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233917 : Forces 13 101 12 [1,6,9,11,8,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329127⟩, step329128⟩, True.intro⟩, True.intro⟩, step329129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329130 : Forces 13 101 13 [1,6,9,0,8,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step394600 : Forces 13 101 14 [1,6,9,12,8,11,0,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step394601 : Forces 13 101 14 [1,6,9,12,8,11,13,10,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step394602 : Forces 13 101 14 [1,6,9,12,8,11,0,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329131 : Forces 13 101 13 [1,6,9,12,8,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394601⟩, True.intro⟩, True.intro⟩, step394602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394603 : Forces 13 101 14 [1,6,9,0,8,11,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394604 : Forces 13 101 14 [1,6,9,13,8,11,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step394605 : Forces 13 101 14 [1,6,9,0,8,11,12,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329132 : Forces 13 101 13 [1,6,9,0,8,11,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329133 : Forces 13 101 13 [1,6,9,0,8,11,0,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233918 : Forces 13 101 12 [1,6,9,0,8,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329131⟩, True.intro⟩, True.intro⟩, step329132⟩, True.intro⟩, True.intro⟩, step329133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329134 : Forces 13 101 13 [1,6,9,0,8,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329135 : Forces 13 101 13 [1,6,9,12,8,0,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step394606 : Forces 13 101 14 [1,6,9,0,8,12,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394607 : Forces 13 101 14 [1,6,9,13,8,12,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step394608 : Forces 13 101 14 [1,6,9,0,8,12,11,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329136 : Forces 13 101 13 [1,6,9,0,8,12,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329137 : Forces 13 101 13 [1,6,9,0,8,0,11,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step233919 : Forces 13 101 12 [1,6,9,0,8,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329135⟩, True.intro⟩, step329136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233920 : Forces 13 101 12 [1,6,9,0,8,0,0,10,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step152929 : Forces 13 101 11 [1,6,9,0,8,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step233916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233917⟩, True.intro⟩, step233918⟩, step233919⟩, True.intro⟩, True.intro⟩, step233920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152930 : Forces 13 101 11 [1,6,9,0,8,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89969 : Forces 13 101 10 [1,6,9,0,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152926⟩, True.intro⟩, step152927⟩, step152928⟩, step152929⟩, True.intro⟩, step152930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152931 : Forces 13 101 11 [1,6,0,9,8,0,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step152932 : Forces 13 101 11 [1,6,10,9,8,0,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step233921 : Forces 13 101 12 [1,6,0,9,8,10,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step233922 : Forces 13 101 12 [1,6,11,9,8,10,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step329138 : Forces 13 101 13 [1,6,0,9,8,10,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329139 : Forces 13 101 13 [1,6,12,9,8,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step329140 : Forces 13 101 13 [1,6,0,9,8,10,11,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step329141 : Forces 13 101 13 [1,6,0,9,8,10,11,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233923 : Forces 13 101 12 [1,6,0,9,8,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329140⟩, True.intro⟩, step329141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329142 : Forces 13 101 13 [1,6,0,9,8,10,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329143 : Forces 13 101 13 [1,6,12,9,8,10,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step329144 : Forces 13 101 13 [1,6,0,9,8,10,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step329145 : Forces 13 101 13 [1,6,0,9,8,10,0,11,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233924 : Forces 13 101 12 [1,6,0,9,8,10,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329144⟩, True.intro⟩, True.intro⟩, step329145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233925 : Forces 13 101 12 [1,6,0,9,8,10,0,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step152933 : Forces 13 101 11 [1,6,0,9,8,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233923⟩, step233924⟩, True.intro⟩, step233925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233926 : Forces 13 101 12 [1,6,0,9,8,0,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step233927 : Forces 13 101 12 [1,6,11,9,8,0,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step329146 : Forces 13 101 13 [1,6,0,9,8,11,10,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329147 : Forces 13 101 13 [1,6,12,9,8,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step394609 : Forces 13 101 14 [1,6,0,9,8,11,10,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394610 : Forces 13 101 14 [1,6,13,9,8,11,10,12,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step394611 : Forces 13 101 14 [1,6,0,9,8,11,10,12,4,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step329148 : Forces 13 101 13 [1,6,0,9,8,11,10,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329149 : Forces 13 101 13 [1,6,0,9,8,11,10,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233928 : Forces 13 101 12 [1,6,0,9,8,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329148⟩, True.intro⟩, step329149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329150 : Forces 13 101 13 [1,6,0,9,8,0,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329151 : Forces 13 101 13 [1,6,12,9,8,0,10,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step394612 : Forces 13 101 14 [1,6,0,9,8,12,10,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394613 : Forces 13 101 14 [1,6,13,9,8,12,10,11,4,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step394614 : Forces 13 101 14 [1,6,0,9,8,12,10,11,4,13,3,2] [] Required := by
  refine collision 5 7 8 12 22 ?_
  decide +kernel

theorem step329152 : Forces 13 101 13 [1,6,0,9,8,12,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329153 : Forces 13 101 13 [1,6,0,9,8,0,10,11,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233929 : Forces 13 101 12 [1,6,0,9,8,0,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329151⟩, True.intro⟩, True.intro⟩, step329152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233930 : Forces 13 101 12 [1,6,0,9,8,0,10,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step152934 : Forces 13 101 11 [1,6,0,9,8,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233927⟩, True.intro⟩, True.intro⟩, step233928⟩, True.intro⟩, step233929⟩, True.intro⟩, step233930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233931 : Forces 13 101 12 [1,6,0,9,8,0,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step233932 : Forces 13 101 12 [1,6,11,9,8,0,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step329154 : Forces 13 101 13 [1,6,0,9,8,11,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329155 : Forces 13 101 13 [1,6,12,9,8,11,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step394615 : Forces 13 101 14 [1,6,0,9,8,11,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394616 : Forces 13 101 14 [1,6,13,9,8,11,12,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step394617 : Forces 13 101 14 [1,6,0,9,8,11,12,10,4,13,3,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step329156 : Forces 13 101 13 [1,6,0,9,8,11,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329157 : Forces 13 101 13 [1,6,0,9,8,11,0,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233933 : Forces 13 101 12 [1,6,0,9,8,11,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329156⟩, True.intro⟩, True.intro⟩, step329157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329158 : Forces 13 101 13 [1,6,0,9,8,0,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329159 : Forces 13 101 13 [1,6,12,9,8,0,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step394618 : Forces 13 101 14 [1,6,0,9,8,12,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394619 : Forces 13 101 14 [1,6,13,9,8,12,11,10,4,0,3,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step394620 : Forces 13 101 14 [1,6,0,9,8,12,11,10,4,13,3,2] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step329160 : Forces 13 101 13 [1,6,0,9,8,12,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329161 : Forces 13 101 13 [1,6,0,9,8,0,11,10,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step233934 : Forces 13 101 12 [1,6,0,9,8,0,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329159⟩, True.intro⟩, True.intro⟩, step329160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233935 : Forces 13 101 12 [1,6,0,9,8,0,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152935 : Forces 13 101 11 [1,6,0,9,8,0,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step233931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233932⟩, True.intro⟩, True.intro⟩, step233933⟩, step233934⟩, True.intro⟩, True.intro⟩, step233935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152936 : Forces 13 101 11 [1,6,0,9,8,0,0,0,4,10,3,2] [] Required := by
  refine collision 3 5 8 11 17 ?_
  decide +kernel

theorem step89970 : Forces 13 101 10 [1,6,0,9,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152932⟩, True.intro⟩, True.intro⟩, step152933⟩, step152934⟩, step152935⟩, True.intro⟩, step152936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152937 : Forces 13 101 11 [1,6,0,0,8,9,0,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step152938 : Forces 13 101 11 [1,6,10,0,8,9,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step233936 : Forces 13 101 12 [1,6,0,10,8,9,0,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step233937 : Forces 13 101 12 [1,6,11,10,8,9,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step329162 : Forces 13 101 13 [1,6,0,10,8,9,11,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329163 : Forces 13 101 13 [1,6,12,10,8,9,11,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step329164 : Forces 13 101 13 [1,6,0,10,8,9,11,12,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step329165 : Forces 13 101 13 [1,6,0,10,8,9,11,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233938 : Forces 13 101 12 [1,6,0,10,8,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329164⟩, True.intro⟩, step329165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329166 : Forces 13 101 13 [1,6,0,10,8,9,0,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329167 : Forces 13 101 13 [1,6,12,10,8,9,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step329168 : Forces 13 101 13 [1,6,0,10,8,9,12,11,4,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step329169 : Forces 13 101 13 [1,6,0,10,8,9,0,11,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233939 : Forces 13 101 12 [1,6,0,10,8,9,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329168⟩, True.intro⟩, True.intro⟩, step329169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233940 : Forces 13 101 12 [1,6,0,10,8,9,0,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step152939 : Forces 13 101 11 [1,6,0,10,8,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233938⟩, step233939⟩, True.intro⟩, step233940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233941 : Forces 13 101 12 [1,6,0,0,8,9,10,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step233942 : Forces 13 101 12 [1,6,11,0,8,9,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step233943 : Forces 13 101 12 [1,6,0,11,8,9,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329170 : Forces 13 101 13 [1,6,0,0,8,9,10,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329171 : Forces 13 101 13 [1,6,12,0,8,9,10,11,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step394621 : Forces 13 101 14 [1,6,0,12,8,9,10,11,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394622 : Forces 13 101 14 [1,6,13,12,8,9,10,11,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step394623 : Forces 13 101 14 [1,6,0,12,8,9,10,11,4,13,3,2] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step329172 : Forces 13 101 13 [1,6,0,12,8,9,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step394621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329173 : Forces 13 101 13 [1,6,0,0,8,9,10,11,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233944 : Forces 13 101 12 [1,6,0,0,8,9,10,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329171⟩, step329172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233945 : Forces 13 101 12 [1,6,0,0,8,9,10,0,4,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] ?_
  decide +kernel

theorem step152940 : Forces 13 101 11 [1,6,0,0,8,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233942⟩, step233943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233944⟩, True.intro⟩, step233945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233946 : Forces 13 101 12 [1,6,0,0,8,9,0,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step233947 : Forces 13 101 12 [1,6,11,0,8,9,0,10,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step329174 : Forces 13 101 13 [1,6,0,11,8,9,0,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329175 : Forces 13 101 13 [1,6,12,11,8,9,0,10,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step394624 : Forces 13 101 14 [1,6,0,11,8,9,12,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394625 : Forces 13 101 14 [1,6,13,11,8,9,12,10,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step394626 : Forces 13 101 14 [1,6,0,11,8,9,12,10,4,13,3,2] [] Required := by
  refine collision 6 8 8 12 22 ?_
  decide +kernel

theorem step329176 : Forces 13 101 13 [1,6,0,11,8,9,12,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329177 : Forces 13 101 13 [1,6,0,11,8,9,0,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233948 : Forces 13 101 12 [1,6,0,11,8,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329176⟩, True.intro⟩, True.intro⟩, step329177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329178 : Forces 13 101 13 [1,6,0,0,8,9,11,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step394627 : Forces 13 101 14 [1,6,12,0,8,9,11,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394628 : Forces 13 101 14 [1,6,12,13,8,9,11,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step394629 : Forces 13 101 14 [1,6,12,0,8,9,11,10,4,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step329179 : Forces 13 101 13 [1,6,12,0,8,9,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329180 : Forces 13 101 13 [1,6,0,12,8,9,11,10,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329181 : Forces 13 101 13 [1,6,0,0,8,9,11,10,4,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step233949 : Forces 13 101 12 [1,6,0,0,8,9,11,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329179⟩, step329180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233950 : Forces 13 101 12 [1,6,0,0,8,9,0,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152941 : Forces 13 101 11 [1,6,0,0,8,9,0,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step233946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233947⟩, step233948⟩, True.intro⟩, True.intro⟩, step233949⟩, True.intro⟩, True.intro⟩, step233950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152942 : Forces 13 101 11 [1,6,0,0,8,9,0,0,4,10,3,2] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step89971 : Forces 13 101 10 [1,6,0,0,8,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152938⟩, step152939⟩, True.intro⟩, True.intro⟩, step152940⟩, step152941⟩, True.intro⟩, step152942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152943 : Forces 13 101 11 [1,6,0,0,8,0,9,0,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step233951 : Forces 13 101 12 [1,6,10,0,8,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step329182 : Forces 13 101 13 [1,6,10,11,8,0,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step329183 : Forces 13 101 13 [1,6,10,11,8,12,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step329184 : Forces 13 101 13 [1,6,10,11,8,0,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329185 : Forces 13 101 13 [1,6,10,11,8,0,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233952 : Forces 13 101 12 [1,6,10,11,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329183⟩, True.intro⟩, step329184⟩, True.intro⟩, step329185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329186 : Forces 13 101 13 [1,6,10,0,8,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step329187 : Forces 13 101 13 [1,6,10,12,8,11,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step329188 : Forces 13 101 13 [1,6,10,0,8,11,9,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step329189 : Forces 13 101 13 [1,6,10,0,8,11,9,0,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233953 : Forces 13 101 12 [1,6,10,0,8,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329188⟩, True.intro⟩, step329189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329190 : Forces 13 101 13 [1,6,10,0,8,0,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329191 : Forces 13 101 13 [1,6,10,12,8,0,9,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step329192 : Forces 13 101 13 [1,6,10,0,8,12,9,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step329193 : Forces 13 101 13 [1,6,10,0,8,0,9,11,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233954 : Forces 13 101 12 [1,6,10,0,8,0,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329191⟩, True.intro⟩, step329192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233955 : Forces 13 101 12 [1,6,10,0,8,0,9,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152944 : Forces 13 101 11 [1,6,10,0,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233952⟩, True.intro⟩, step233953⟩, True.intro⟩, step233954⟩, True.intro⟩, step233955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233956 : Forces 13 101 12 [1,6,0,10,8,0,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step233957 : Forces 13 101 12 [1,6,11,10,8,0,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step329194 : Forces 13 101 13 [1,6,0,10,8,11,9,0,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step329195 : Forces 13 101 13 [1,6,12,10,8,11,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step394630 : Forces 13 101 14 [1,6,0,10,8,11,9,12,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step394631 : Forces 13 101 14 [1,6,13,10,8,11,9,12,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step394632 : Forces 13 101 14 [1,6,0,10,8,11,9,12,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step329196 : Forces 13 101 13 [1,6,0,10,8,11,9,12,4,0,3,2] [] Required := by
  refine splitGap ?_ step394630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329197 : Forces 13 101 13 [1,6,0,10,8,11,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step233958 : Forces 13 101 12 [1,6,0,10,8,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step329194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329196⟩, True.intro⟩, step329197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329198 : Forces 13 101 13 [1,6,0,10,8,0,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329199 : Forces 13 101 13 [1,6,12,10,8,0,9,11,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step329200 : Forces 13 101 13 [1,6,0,10,8,12,9,11,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step329201 : Forces 13 101 13 [1,6,0,10,8,0,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233959 : Forces 13 101 12 [1,6,0,10,8,0,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329199⟩, True.intro⟩, True.intro⟩, step329200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233960 : Forces 13 101 12 [1,6,0,10,8,0,9,0,4,11,3,2] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step152945 : Forces 13 101 11 [1,6,0,10,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233957⟩, True.intro⟩, True.intro⟩, step233958⟩, True.intro⟩, step233959⟩, True.intro⟩, step233960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233961 : Forces 13 101 12 [1,6,0,0,8,10,9,0,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step233962 : Forces 13 101 12 [1,6,11,0,8,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step233963 : Forces 13 101 12 [1,6,0,11,8,10,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step329202 : Forces 13 101 13 [1,6,0,0,8,10,9,11,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329203 : Forces 13 101 13 [1,6,12,0,8,10,9,11,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step329204 : Forces 13 101 13 [1,6,0,12,8,10,9,11,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step329205 : Forces 13 101 13 [1,6,0,0,8,10,9,11,4,12,3,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step233964 : Forces 13 101 12 [1,6,0,0,8,10,9,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step329202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329203⟩, step329204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233965 : Forces 13 101 12 [1,6,0,0,8,10,9,0,4,11,3,2] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step152946 : Forces 13 101 11 [1,6,0,0,8,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step233961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233962⟩, step233963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233964⟩, True.intro⟩, step233965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233966 : Forces 13 101 12 [1,6,0,0,8,0,9,10,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step329206 : Forces 13 101 13 [1,6,11,0,8,0,9,10,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329207 : Forces 13 101 13 [1,6,11,12,8,0,9,10,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step394633 : Forces 13 101 14 [1,6,11,0,8,12,9,10,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step394634 : Forces 13 101 14 [1,6,11,13,8,12,9,10,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step394635 : Forces 13 101 14 [1,6,11,0,8,12,9,10,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329208 : Forces 13 101 13 [1,6,11,0,8,12,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step394633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329209 : Forces 13 101 13 [1,6,11,0,8,0,9,10,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233967 : Forces 13 101 12 [1,6,11,0,8,0,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step329206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329207⟩, True.intro⟩, step329208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233968 : Forces 13 101 12 [1,6,0,11,8,0,9,10,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step233969 : Forces 13 101 12 [1,6,0,0,8,11,9,10,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step233970 : Forces 13 101 12 [1,6,0,0,8,0,9,10,4,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step152947 : Forces 13 101 11 [1,6,0,0,8,0,9,10,4,0,3,2] [] Required := by
  refine splitGap ?_ step233966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233967⟩, step233968⟩, True.intro⟩, step233969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152948 : Forces 13 101 11 [1,6,0,0,8,0,9,0,4,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89972 : Forces 13 101 10 [1,6,0,0,8,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step152943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152944⟩, step152945⟩, True.intro⟩, step152946⟩, True.intro⟩, step152947⟩, True.intro⟩, step152948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152949 : Forces 13 101 11 [1,6,0,0,8,0,0,9,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step233971 : Forces 13 101 12 [1,6,10,0,8,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step329210 : Forces 13 101 13 [1,6,10,11,8,0,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step428432 : Forces 13 101 15 [1,6,10,11,8,12,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428433 : Forces 13 101 15 [1,6,10,11,8,12,14,9,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step428434 : Forces 13 101 15 [1,6,10,11,8,12,0,9,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step394636 : Forces 13 101 14 [1,6,10,11,8,12,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428433⟩, True.intro⟩, True.intro⟩, step428434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329211 : Forces 13 101 13 [1,6,10,11,8,12,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394636
  decide +kernel

theorem step329212 : Forces 13 101 13 [1,6,10,11,8,0,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step329213 : Forces 13 101 13 [1,6,10,11,8,0,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233972 : Forces 13 101 12 [1,6,10,11,8,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329211⟩, step329212⟩, True.intro⟩, True.intro⟩, step329213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329214 : Forces 13 101 13 [1,6,10,0,8,11,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428435 : Forces 13 101 15 [1,6,10,12,8,11,0,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step443048 : Forces 13 101 16 [1,6,10,12,8,11,14,9,4,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step443049 : Forces 13 101 16 [1,6,10,12,8,11,14,9,4,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step428436 : Forces 13 101 15 [1,6,10,12,8,11,14,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step443048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428437 : Forces 13 101 15 [1,6,10,12,8,11,0,9,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394637 : Forces 13 101 14 [1,6,10,12,8,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428436⟩, True.intro⟩, True.intro⟩, step428437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329215 : Forces 13 101 13 [1,6,10,12,8,11,0,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394637
  decide +kernel

theorem step428438 : Forces 13 101 15 [1,6,10,0,8,11,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428439 : Forces 13 101 15 [1,6,10,14,8,11,12,9,4,0,3,2] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step428440 : Forces 13 101 15 [1,6,10,0,8,11,12,9,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394638 : Forces 13 101 14 [1,6,10,0,8,11,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329216 : Forces 13 101 13 [1,6,10,0,8,11,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394638
  decide +kernel

theorem step329217 : Forces 13 101 13 [1,6,10,0,8,11,0,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233973 : Forces 13 101 12 [1,6,10,0,8,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329215⟩, True.intro⟩, True.intro⟩, step329216⟩, True.intro⟩, True.intro⟩, step329217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329218 : Forces 13 101 13 [1,6,10,0,8,0,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329219 : Forces 13 101 13 [1,6,10,12,8,0,11,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step329220 : Forces 13 101 13 [1,6,10,0,8,12,11,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step329221 : Forces 13 101 13 [1,6,10,0,8,0,11,9,4,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step233974 : Forces 13 101 12 [1,6,10,0,8,0,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329219⟩, True.intro⟩, step329220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233975 : Forces 13 101 12 [1,6,10,0,8,0,0,9,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step152950 : Forces 13 101 11 [1,6,10,0,8,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step233972⟩, True.intro⟩, step233973⟩, step233974⟩, True.intro⟩, True.intro⟩, step233975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233976 : Forces 13 101 12 [1,6,0,10,8,0,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step233977 : Forces 13 101 12 [1,6,11,10,8,0,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step329222 : Forces 13 101 13 [1,6,0,10,8,11,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329223 : Forces 13 101 13 [1,6,12,10,8,11,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step428441 : Forces 13 101 15 [1,6,0,10,8,11,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428442 : Forces 13 101 15 [1,6,14,10,8,11,12,9,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step428443 : Forces 13 101 15 [1,6,0,10,8,11,12,9,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394639 : Forces 13 101 14 [1,6,0,10,8,11,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329224 : Forces 13 101 13 [1,6,0,10,8,11,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394639
  decide +kernel

theorem step329225 : Forces 13 101 13 [1,6,0,10,8,11,0,9,4,12,3,2] [] Required := by
  refine collision 4 6 8 11 19 ?_
  decide +kernel

theorem step233978 : Forces 13 101 12 [1,6,0,10,8,11,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329223⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329224⟩, True.intro⟩, True.intro⟩, step329225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329226 : Forces 13 101 13 [1,6,0,10,8,0,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step329227 : Forces 13 101 13 [1,6,12,10,8,0,11,9,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step329228 : Forces 13 101 13 [1,6,0,10,8,12,11,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step329229 : Forces 13 101 13 [1,6,0,10,8,0,11,9,4,12,3,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step233979 : Forces 13 101 12 [1,6,0,10,8,0,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329227⟩, True.intro⟩, True.intro⟩, step329228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233980 : Forces 13 101 12 [1,6,0,10,8,0,0,9,4,11,3,2] [] Required := by
  refine collision 3 5 8 11 18 ?_
  decide +kernel

theorem step152951 : Forces 13 101 11 [1,6,0,10,8,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233977⟩, True.intro⟩, True.intro⟩, step233978⟩, step233979⟩, True.intro⟩, True.intro⟩, step233980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233981 : Forces 13 101 12 [1,6,0,0,8,10,0,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step233982 : Forces 13 101 12 [1,6,11,0,8,10,0,9,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step329230 : Forces 13 101 13 [1,6,0,11,8,10,0,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step329231 : Forces 13 101 13 [1,6,12,11,8,10,0,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step428444 : Forces 13 101 15 [1,6,0,11,8,10,12,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428445 : Forces 13 101 15 [1,6,14,11,8,10,12,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428446 : Forces 13 101 15 [1,6,0,11,8,10,12,9,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step394640 : Forces 13 101 14 [1,6,0,11,8,10,12,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329232 : Forces 13 101 13 [1,6,0,11,8,10,12,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394640
  decide +kernel

theorem step329233 : Forces 13 101 13 [1,6,0,11,8,10,0,9,4,12,3,2] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step233983 : Forces 13 101 12 [1,6,0,11,8,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329232⟩, True.intro⟩, True.intro⟩, step329233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329234 : Forces 13 101 13 [1,6,0,0,8,10,11,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step329235 : Forces 13 101 13 [1,6,12,0,8,10,11,9,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step329236 : Forces 13 101 13 [1,6,0,12,8,10,11,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step329237 : Forces 13 101 13 [1,6,0,0,8,10,11,9,4,12,3,2] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step233984 : Forces 13 101 12 [1,6,0,0,8,10,11,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step329235⟩, step329236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233985 : Forces 13 101 12 [1,6,0,0,8,10,0,9,4,11,3,2] [] Required := by
  refine collision 4 6 8 11 18 ?_
  decide +kernel

theorem step152952 : Forces 13 101 11 [1,6,0,0,8,10,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233982⟩, step233983⟩, True.intro⟩, True.intro⟩, step233984⟩, True.intro⟩, True.intro⟩, step233985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233986 : Forces 13 101 12 [1,6,0,0,8,0,10,9,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step329238 : Forces 13 101 13 [1,6,11,0,8,0,10,9,4,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step329239 : Forces 13 101 13 [1,6,11,12,8,0,10,9,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step428447 : Forces 13 101 15 [1,6,11,0,8,12,10,9,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428448 : Forces 13 101 15 [1,6,11,14,8,12,10,9,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step428449 : Forces 13 101 15 [1,6,11,0,8,12,10,9,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step394641 : Forces 13 101 14 [1,6,11,0,8,12,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step428447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step329240 : Forces 13 101 13 [1,6,11,0,8,12,10,9,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step394641
  decide +kernel

theorem step329241 : Forces 13 101 13 [1,6,11,0,8,0,10,9,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step233987 : Forces 13 101 12 [1,6,11,0,8,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step329238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step329239⟩, True.intro⟩, step329240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step329241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step233988 : Forces 13 101 12 [1,6,0,11,8,0,10,9,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step233989 : Forces 13 101 12 [1,6,0,0,8,11,10,9,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step233990 : Forces 13 101 12 [1,6,0,0,8,0,10,9,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step152953 : Forces 13 101 11 [1,6,0,0,8,0,10,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step233986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step233987⟩, step233988⟩, True.intro⟩, step233989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step233990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152954 : Forces 13 101 11 [1,6,0,0,8,0,0,9,4,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step89973 : Forces 13 101 10 [1,6,0,0,8,0,0,9,4,0,3,2] [] Required := by
  refine splitGap ?_ step152949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152950⟩, step152951⟩, True.intro⟩, step152952⟩, step152953⟩, True.intro⟩, True.intro⟩, step152954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89974 : Forces 13 101 10 [1,6,0,0,8,0,0,0,4,9,3,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step43299 : Forces 13 101 9 [1,6,0,0,8,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step89968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89969⟩, step89970⟩, True.intro⟩, step89971⟩, step89972⟩, step89973⟩, True.intro⟩, step89974⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
