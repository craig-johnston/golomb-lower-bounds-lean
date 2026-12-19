import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33167 : Forces 13 101 9 [1,3,0,0,6,0,0,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step129284 : Forces 13 101 11 [1,3,8,0,6,0,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step129285 : Forces 13 101 11 [1,3,8,10,6,0,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step129286 : Forces 13 101 11 [1,3,8,0,6,10,0,0,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step372767 : Forces 13 101 14 [1,3,8,0,6,0,10,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step372768 : Forces 13 101 14 [1,3,8,13,6,0,10,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step415936 : Forces 13 101 15 [1,3,8,0,6,13,10,0,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step415937 : Forces 13 101 15 [1,3,8,14,6,13,10,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step415938 : Forces 13 101 15 [1,3,8,0,6,13,10,14,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step415939 : Forces 13 101 15 [1,3,8,0,6,13,10,0,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step372769 : Forces 13 101 14 [1,3,8,0,6,13,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step415936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415938⟩, True.intro⟩, step415939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415940 : Forces 13 101 15 [1,3,8,0,6,0,10,13,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step415941 : Forces 13 101 15 [1,3,8,14,6,0,10,13,5,0,7,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step437053 : Forces 13 101 16 [1,3,8,0,6,14,10,13,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437054 : Forces 13 101 16 [1,3,8,15,6,14,10,13,5,0,7,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step437055 : Forces 13 101 16 [1,3,8,0,6,14,10,13,5,15,7,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step415942 : Forces 13 101 15 [1,3,8,0,6,14,10,13,5,0,7,2] [] Required := by
  refine splitGap ?_ step437053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415943 : Forces 13 101 15 [1,3,8,0,6,0,10,13,5,14,7,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step372770 : Forces 13 101 14 [1,3,8,0,6,0,10,13,5,0,7,2] [] Required := by
  refine splitGap ?_ step415940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415941⟩, True.intro⟩, step415942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372771 : Forces 13 101 14 [1,3,8,0,6,0,10,0,5,13,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x2a4a0e3c731468a41852082902),(4445,p 0x8420318c)] ?_
  decide +kernel

theorem step294770 : Forces 13 101 13 [1,3,8,0,6,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step372767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372768⟩, True.intro⟩, step372769⟩, True.intro⟩, step372770⟩, True.intro⟩, step372771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204021 : Forces 13 101 12 [1,3,8,0,6,0,10,0,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step294770
  decide +kernel

theorem step129287 : Forces 13 101 11 [1,3,8,0,6,0,10,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step204021
  decide +kernel

theorem step129288 : Forces 13 101 11 [1,3,8,0,6,0,0,10,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step129289 : Forces 13 101 11 [1,3,8,0,6,0,0,0,5,10,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf3463142908),(3334,p 0x113c63182108)] ?_
  decide +kernel

theorem step71216 : Forces 13 101 10 [1,3,8,0,6,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129285⟩, True.intro⟩, step129286⟩, step129287⟩, step129288⟩, True.intro⟩, step129289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33168 : Forces 13 101 9 [1,3,8,0,6,0,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71216
  decide +kernel

theorem step129290 : Forces 13 101 11 [1,3,0,8,6,0,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step129291 : Forces 13 101 11 [1,3,10,8,6,0,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step204022 : Forces 13 101 12 [1,3,0,8,6,10,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204023 : Forces 13 101 12 [1,3,11,8,6,10,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step294771 : Forces 13 101 13 [1,3,0,8,6,10,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294772 : Forces 13 101 13 [1,3,12,8,6,10,11,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step372772 : Forces 13 101 14 [1,3,0,8,6,10,11,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372773 : Forces 13 101 14 [1,3,13,8,6,10,11,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372774 : Forces 13 101 14 [1,3,0,8,6,10,11,12,5,13,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step294773 : Forces 13 101 13 [1,3,0,8,6,10,11,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294774 : Forces 13 101 13 [1,3,0,8,6,10,11,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step204024 : Forces 13 101 12 [1,3,0,8,6,10,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294773⟩, True.intro⟩, step294774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204025 : Forces 13 101 12 [1,3,0,8,6,10,0,11,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204026 : Forces 13 101 12 [1,3,0,8,6,10,0,0,5,11,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129292 : Forces 13 101 11 [1,3,0,8,6,10,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204024⟩, step204025⟩, True.intro⟩, step204026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204027 : Forces 13 101 12 [1,3,0,8,6,0,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204028 : Forces 13 101 12 [1,3,11,8,6,0,10,0,5,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step294775 : Forces 13 101 13 [1,3,0,8,6,11,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294776 : Forces 13 101 13 [1,3,12,8,6,11,10,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step294777 : Forces 13 101 13 [1,3,0,8,6,11,10,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294778 : Forces 13 101 13 [1,3,0,8,6,11,10,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step204029 : Forces 13 101 12 [1,3,0,8,6,11,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294777⟩, True.intro⟩, step294778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294779 : Forces 13 101 13 [1,3,0,8,6,0,10,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294780 : Forces 13 101 13 [1,3,12,8,6,0,10,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294781 : Forces 13 101 13 [1,3,0,8,6,12,10,11,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step294782 : Forces 13 101 13 [1,3,0,8,6,0,10,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204030 : Forces 13 101 12 [1,3,0,8,6,0,10,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step294779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294780⟩, True.intro⟩, True.intro⟩, step294781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294783 : Forces 13 101 13 [1,3,0,8,6,0,10,0,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294784 : Forces 13 101 13 [1,3,12,8,6,0,10,0,5,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step294785 : Forces 13 101 13 [1,3,0,8,6,12,10,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step372775 : Forces 13 101 14 [1,3,0,8,6,0,10,12,5,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step372776 : Forces 13 101 14 [1,3,13,8,6,0,10,12,5,11,7,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step372777 : Forces 13 101 14 [1,3,0,8,6,13,10,12,5,11,7,2] [] Required := by
  refine collision 5 7 8 11 23 ?_
  decide +kernel

theorem step294786 : Forces 13 101 13 [1,3,0,8,6,0,10,12,5,11,7,2] [] Required := by
  refine splitGap ?_ step372775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372776⟩, True.intro⟩, True.intro⟩, step372777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204031 : Forces 13 101 12 [1,3,0,8,6,0,10,0,5,11,7,2] [] Required := by
  refine splitGap ?_ step294783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294784⟩, True.intro⟩, True.intro⟩, step294785⟩, True.intro⟩, step294786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129293 : Forces 13 101 11 [1,3,0,8,6,0,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204028⟩, True.intro⟩, True.intro⟩, step204029⟩, True.intro⟩, step204030⟩, True.intro⟩, step204031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204032 : Forces 13 101 12 [1,3,0,8,6,0,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step204033 : Forces 13 101 12 [1,3,11,8,6,0,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294787 : Forces 13 101 13 [1,3,0,8,6,11,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294788 : Forces 13 101 13 [1,3,12,8,6,11,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372778 : Forces 13 101 14 [1,3,0,8,6,11,12,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372779 : Forces 13 101 14 [1,3,13,8,6,11,12,10,5,0,7,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step372780 : Forces 13 101 14 [1,3,0,8,6,11,12,10,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step294789 : Forces 13 101 13 [1,3,0,8,6,11,12,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294790 : Forces 13 101 13 [1,3,0,8,6,11,0,10,5,12,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204034 : Forces 13 101 12 [1,3,0,8,6,11,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294789⟩, True.intro⟩, True.intro⟩, step294790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294791 : Forces 13 101 13 [1,3,0,8,6,0,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294792 : Forces 13 101 13 [1,3,12,8,6,0,11,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294793 : Forces 13 101 13 [1,3,0,8,6,12,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step294794 : Forces 13 101 13 [1,3,0,8,6,0,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204035 : Forces 13 101 12 [1,3,0,8,6,0,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294792⟩, True.intro⟩, True.intro⟩, step294793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294795 : Forces 13 101 13 [1,3,0,8,6,0,0,10,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step294796 : Forces 13 101 13 [1,3,12,8,6,0,0,10,5,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step294797 : Forces 13 101 13 [1,3,0,8,6,12,0,10,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step294798 : Forces 13 101 13 [1,3,0,8,6,0,12,10,5,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step204036 : Forces 13 101 12 [1,3,0,8,6,0,0,10,5,11,7,2] [] Required := by
  refine splitGap ?_ step294795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294796⟩, True.intro⟩, True.intro⟩, step294797⟩, step294798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129294 : Forces 13 101 11 [1,3,0,8,6,0,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204033⟩, True.intro⟩, True.intro⟩, step204034⟩, step204035⟩, True.intro⟩, True.intro⟩, step204036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204037 : Forces 13 101 12 [1,3,0,8,6,0,0,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step204038 : Forces 13 101 12 [1,3,11,8,6,0,0,0,5,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step204039 : Forces 13 101 12 [1,3,0,8,6,11,0,0,5,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step294799 : Forces 13 101 13 [1,3,0,8,6,0,11,0,5,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step294800 : Forces 13 101 13 [1,3,12,8,6,0,11,0,5,10,7,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step372781 : Forces 13 101 14 [1,3,0,8,6,12,11,0,5,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step372782 : Forces 13 101 14 [1,3,13,8,6,12,11,0,5,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step372783 : Forces 13 101 14 [1,3,0,8,6,12,11,13,5,10,7,2] [] Required := by
  refine collision 6 8 8 12 24 ?_
  decide +kernel

theorem step294801 : Forces 13 101 13 [1,3,0,8,6,12,11,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step372781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294802 : Forces 13 101 13 [1,3,0,8,6,0,11,12,5,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step204040 : Forces 13 101 12 [1,3,0,8,6,0,11,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step294799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294800⟩, True.intro⟩, True.intro⟩, step294801⟩, True.intro⟩, step294802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294803 : Forces 13 101 13 [1,3,0,8,6,0,0,11,5,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step294804 : Forces 13 101 13 [1,3,12,8,6,0,0,11,5,10,7,2] [] Required := by
  refine collision 0 4 8 12 24 ?_
  decide +kernel

theorem step294805 : Forces 13 101 13 [1,3,0,8,6,12,0,11,5,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step372784 : Forces 13 101 14 [1,3,0,8,6,0,12,11,5,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step372785 : Forces 13 101 14 [1,3,13,8,6,0,12,11,5,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step372786 : Forces 13 101 14 [1,3,0,8,6,13,12,11,5,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step294806 : Forces 13 101 13 [1,3,0,8,6,0,12,11,5,10,7,2] [] Required := by
  refine splitGap ?_ step372784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372785⟩, True.intro⟩, True.intro⟩, step372786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204041 : Forces 13 101 12 [1,3,0,8,6,0,0,11,5,10,7,2] [] Required := by
  refine splitGap ?_ step294803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294804⟩, True.intro⟩, True.intro⟩, step294805⟩, step294806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129295 : Forces 13 101 11 [1,3,0,8,6,0,0,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204038⟩, True.intro⟩, True.intro⟩, step204039⟩, step204040⟩, step204041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71217 : Forces 13 101 10 [1,3,0,8,6,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129291⟩, True.intro⟩, True.intro⟩, step129292⟩, step129293⟩, step129294⟩, True.intro⟩, step129295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33169 : Forces 13 101 9 [1,3,0,8,6,0,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71217
  decide +kernel

theorem step129296 : Forces 13 101 11 [1,3,0,0,6,8,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step129297 : Forces 13 101 11 [1,3,10,0,6,8,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step204042 : Forces 13 101 12 [1,3,0,10,6,8,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204043 : Forces 13 101 12 [1,3,11,10,6,8,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step294807 : Forces 13 101 13 [1,3,0,10,6,8,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294808 : Forces 13 101 13 [1,3,12,10,6,8,11,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step372787 : Forces 13 101 14 [1,3,0,10,6,8,11,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372788 : Forces 13 101 14 [1,3,13,10,6,8,11,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372789 : Forces 13 101 14 [1,3,0,10,6,8,11,12,5,13,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step294809 : Forces 13 101 13 [1,3,0,10,6,8,11,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294810 : Forces 13 101 13 [1,3,0,10,6,8,11,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step204044 : Forces 13 101 12 [1,3,0,10,6,8,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294809⟩, True.intro⟩, step294810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204045 : Forces 13 101 12 [1,3,0,10,6,8,0,11,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204046 : Forces 13 101 12 [1,3,0,10,6,8,0,0,5,11,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129298 : Forces 13 101 11 [1,3,0,10,6,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204044⟩, step204045⟩, True.intro⟩, step204046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204047 : Forces 13 101 12 [1,3,0,0,6,8,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step204048 : Forces 13 101 12 [1,3,11,0,6,8,10,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step294811 : Forces 13 101 13 [1,3,0,11,6,8,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294812 : Forces 13 101 13 [1,3,12,11,6,8,10,0,5,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step294813 : Forces 13 101 13 [1,3,0,11,6,8,10,12,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294814 : Forces 13 101 13 [1,3,0,11,6,8,10,0,5,12,7,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step204049 : Forces 13 101 12 [1,3,0,11,6,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294813⟩, True.intro⟩, step294814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294815 : Forces 13 101 13 [1,3,0,0,6,8,10,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294816 : Forces 13 101 13 [1,3,12,0,6,8,10,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step294817 : Forces 13 101 13 [1,3,0,12,6,8,10,11,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step294818 : Forces 13 101 13 [1,3,0,0,6,8,10,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204050 : Forces 13 101 12 [1,3,0,0,6,8,10,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step294815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294816⟩, step294817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204051 : Forces 13 101 12 [1,3,0,0,6,8,10,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step129299 : Forces 13 101 11 [1,3,0,0,6,8,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204048⟩, step204049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204050⟩, True.intro⟩, step204051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204052 : Forces 13 101 12 [1,3,0,0,6,8,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step204053 : Forces 13 101 12 [1,3,11,0,6,8,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294819 : Forces 13 101 13 [1,3,0,11,6,8,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294820 : Forces 13 101 13 [1,3,12,11,6,8,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372790 : Forces 13 101 14 [1,3,0,11,6,8,12,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372791 : Forces 13 101 14 [1,3,13,11,6,8,12,10,5,0,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step372792 : Forces 13 101 14 [1,3,0,11,6,8,12,10,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step294821 : Forces 13 101 13 [1,3,0,11,6,8,12,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294822 : Forces 13 101 13 [1,3,0,11,6,8,0,10,5,12,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step204054 : Forces 13 101 12 [1,3,0,11,6,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294821⟩, True.intro⟩, True.intro⟩, step294822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294823 : Forces 13 101 13 [1,3,0,0,6,8,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294824 : Forces 13 101 13 [1,3,12,0,6,8,11,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294825 : Forces 13 101 13 [1,3,0,12,6,8,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step294826 : Forces 13 101 13 [1,3,0,0,6,8,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204055 : Forces 13 101 12 [1,3,0,0,6,8,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294824⟩, step294825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294827 : Forces 13 101 13 [1,3,0,0,6,8,0,10,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step294828 : Forces 13 101 13 [1,3,12,0,6,8,0,10,5,11,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step294829 : Forces 13 101 13 [1,3,0,12,6,8,0,10,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step294830 : Forces 13 101 13 [1,3,0,0,6,8,12,10,5,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step204056 : Forces 13 101 12 [1,3,0,0,6,8,0,10,5,11,7,2] [] Required := by
  refine splitGap ?_ step294827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294828⟩, step294829⟩, True.intro⟩, True.intro⟩, step294830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129300 : Forces 13 101 11 [1,3,0,0,6,8,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204053⟩, step204054⟩, True.intro⟩, True.intro⟩, step204055⟩, True.intro⟩, True.intro⟩, step204056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204057 : Forces 13 101 12 [1,3,0,0,6,8,0,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step204058 : Forces 13 101 12 [1,3,11,0,6,8,0,0,5,10,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204059 : Forces 13 101 12 [1,3,0,11,6,8,0,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step204060 : Forces 13 101 12 [1,3,0,0,6,8,11,0,5,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step294831 : Forces 13 101 13 [1,3,0,0,6,8,0,11,5,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step294832 : Forces 13 101 13 [1,3,12,0,6,8,0,11,5,10,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step294833 : Forces 13 101 13 [1,3,0,12,6,8,0,11,5,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step294834 : Forces 13 101 13 [1,3,0,0,6,8,12,11,5,10,7,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step204061 : Forces 13 101 12 [1,3,0,0,6,8,0,11,5,10,7,2] [] Required := by
  refine splitGap ?_ step294831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294832⟩, step294833⟩, True.intro⟩, True.intro⟩, step294834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129301 : Forces 13 101 11 [1,3,0,0,6,8,0,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204058⟩, step204059⟩, True.intro⟩, True.intro⟩, step204060⟩, step204061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71218 : Forces 13 101 10 [1,3,0,0,6,8,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129297⟩, step129298⟩, True.intro⟩, True.intro⟩, step129299⟩, step129300⟩, True.intro⟩, step129301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33170 : Forces 13 101 9 [1,3,0,0,6,8,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71218
  decide +kernel

theorem step129302 : Forces 13 101 11 [1,3,0,0,6,0,8,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204062 : Forces 13 101 12 [1,3,10,0,6,0,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step204063 : Forces 13 101 12 [1,3,10,11,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step294835 : Forces 13 101 13 [1,3,10,0,6,11,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step294836 : Forces 13 101 13 [1,3,10,12,6,11,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step294837 : Forces 13 101 13 [1,3,10,0,6,11,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294838 : Forces 13 101 13 [1,3,10,0,6,11,8,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step204064 : Forces 13 101 12 [1,3,10,0,6,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294837⟩, True.intro⟩, step294838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294839 : Forces 13 101 13 [1,3,10,0,6,0,8,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step437056 : Forces 13 101 16 [1,3,10,12,6,0,8,11,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449695 : Forces 13 101 18 [1,3,10,12,6,15,8,11,5,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449696 : Forces 13 101 18 [1,3,10,12,6,15,8,11,5,17,7,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step446128 : Forces 13 101 17 [1,3,10,12,6,15,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step449695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437057 : Forces 13 101 16 [1,3,10,12,6,15,8,11,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step446128
  decide +kernel

theorem step437058 : Forces 13 101 16 [1,3,10,12,6,0,8,11,5,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step415944 : Forces 13 101 15 [1,3,10,12,6,0,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step437056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372793 : Forces 13 101 14 [1,3,10,12,6,0,8,11,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step415944
  decide +kernel

theorem step294840 : Forces 13 101 13 [1,3,10,12,6,0,8,11,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step372793
  decide +kernel

theorem step437059 : Forces 13 101 16 [1,3,10,0,6,12,8,11,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437060 : Forces 13 101 16 [1,3,10,15,6,12,8,11,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step437061 : Forces 13 101 16 [1,3,10,0,6,12,8,11,5,15,7,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step415945 : Forces 13 101 15 [1,3,10,0,6,12,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step437059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372794 : Forces 13 101 14 [1,3,10,0,6,12,8,11,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step415945
  decide +kernel

theorem step294841 : Forces 13 101 13 [1,3,10,0,6,12,8,11,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step372794
  decide +kernel

theorem step294842 : Forces 13 101 13 [1,3,10,0,6,0,8,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step204065 : Forces 13 101 12 [1,3,10,0,6,0,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step294839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294840⟩, True.intro⟩, step294841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294843 : Forces 13 101 13 [1,3,10,0,6,0,8,0,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step294844 : Forces 13 101 13 [1,3,10,12,6,0,8,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step294845 : Forces 13 101 13 [1,3,10,0,6,12,8,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step294846 : Forces 13 101 13 [1,3,10,0,6,0,8,12,5,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204066 : Forces 13 101 12 [1,3,10,0,6,0,8,0,5,11,7,2] [] Required := by
  refine splitGap ?_ step294843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294844⟩, True.intro⟩, step294845⟩, True.intro⟩, step294846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129303 : Forces 13 101 11 [1,3,10,0,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step204063⟩, True.intro⟩, step204064⟩, True.intro⟩, step204065⟩, True.intro⟩, step204066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204067 : Forces 13 101 12 [1,3,0,10,6,0,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step204068 : Forces 13 101 12 [1,3,11,10,6,0,8,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step294847 : Forces 13 101 13 [1,3,0,10,6,11,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294848 : Forces 13 101 13 [1,3,12,10,6,11,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step294849 : Forces 13 101 13 [1,3,0,10,6,11,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step294850 : Forces 13 101 13 [1,3,0,10,6,11,8,0,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step204069 : Forces 13 101 12 [1,3,0,10,6,11,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294849⟩, True.intro⟩, step294850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204070 : Forces 13 101 12 [1,3,0,10,6,0,8,11,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step204071 : Forces 13 101 12 [1,3,0,10,6,0,8,0,5,11,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129304 : Forces 13 101 11 [1,3,0,10,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204068⟩, True.intro⟩, True.intro⟩, step204069⟩, True.intro⟩, step204070⟩, True.intro⟩, step204071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204072 : Forces 13 101 12 [1,3,0,0,6,10,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step294851 : Forces 13 101 13 [1,3,11,0,6,10,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step294852 : Forces 13 101 13 [1,3,11,12,6,10,8,0,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step372795 : Forces 13 101 14 [1,3,11,0,6,10,8,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step372796 : Forces 13 101 14 [1,3,11,13,6,10,8,12,5,0,7,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step372797 : Forces 13 101 14 [1,3,11,0,6,10,8,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step294853 : Forces 13 101 13 [1,3,11,0,6,10,8,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294854 : Forces 13 101 13 [1,3,11,0,6,10,8,0,5,12,7,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step204073 : Forces 13 101 12 [1,3,11,0,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294853⟩, True.intro⟩, step294854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294855 : Forces 13 101 13 [1,3,0,11,6,10,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step294856 : Forces 13 101 13 [1,3,12,11,6,10,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step294857 : Forces 13 101 13 [1,3,0,11,6,10,8,12,5,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step294858 : Forces 13 101 13 [1,3,0,11,6,10,8,0,5,12,7,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step204074 : Forces 13 101 12 [1,3,0,11,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step294855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294857⟩, True.intro⟩, step294858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204075 : Forces 13 101 12 [1,3,0,0,6,10,8,11,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204076 : Forces 13 101 12 [1,3,0,0,6,10,8,0,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step129305 : Forces 13 101 11 [1,3,0,0,6,10,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204073⟩, step204074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204075⟩, True.intro⟩, step204076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204077 : Forces 13 101 12 [1,3,0,0,6,0,8,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step204078 : Forces 13 101 12 [1,3,11,0,6,0,8,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step294859 : Forces 13 101 13 [1,3,0,11,6,0,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294860 : Forces 13 101 13 [1,3,12,11,6,0,8,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294861 : Forces 13 101 13 [1,3,0,11,6,12,8,10,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step294862 : Forces 13 101 13 [1,3,0,11,6,0,8,10,5,12,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step204079 : Forces 13 101 12 [1,3,0,11,6,0,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294860⟩, True.intro⟩, True.intro⟩, step294861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294863 : Forces 13 101 13 [1,3,0,0,6,11,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294864 : Forces 13 101 13 [1,3,12,0,6,11,8,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step294865 : Forces 13 101 13 [1,3,0,12,6,11,8,10,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step294866 : Forces 13 101 13 [1,3,0,0,6,11,8,10,5,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step204080 : Forces 13 101 12 [1,3,0,0,6,11,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step294863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294864⟩, step294865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204081 : Forces 13 101 12 [1,3,0,0,6,0,8,10,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129306 : Forces 13 101 11 [1,3,0,0,6,0,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204078⟩, step204079⟩, True.intro⟩, step204080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204082 : Forces 13 101 12 [1,3,0,0,6,0,8,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step204083 : Forces 13 101 12 [1,3,11,0,6,0,8,0,5,10,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204084 : Forces 13 101 12 [1,3,0,11,6,0,8,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step204085 : Forces 13 101 12 [1,3,0,0,6,11,8,0,5,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step204086 : Forces 13 101 12 [1,3,0,0,6,0,8,11,5,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129307 : Forces 13 101 11 [1,3,0,0,6,0,8,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204083⟩, step204084⟩, True.intro⟩, step204085⟩, True.intro⟩, step204086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71219 : Forces 13 101 10 [1,3,0,0,6,0,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129303⟩, step129304⟩, True.intro⟩, step129305⟩, True.intro⟩, step129306⟩, True.intro⟩, step129307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33171 : Forces 13 101 9 [1,3,0,0,6,0,8,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71219
  decide +kernel

theorem step129308 : Forces 13 101 11 [1,3,0,0,6,0,0,8,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step129309 : Forces 13 101 11 [1,3,10,0,6,0,0,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step204087 : Forces 13 101 12 [1,3,0,10,6,0,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step204088 : Forces 13 101 12 [1,3,11,10,6,0,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134473143188),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step294867 : Forces 13 101 13 [1,3,0,10,6,11,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294868 : Forces 13 101 13 [1,3,12,10,6,11,0,8,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step415946 : Forces 13 101 15 [1,3,0,10,6,11,12,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415947 : Forces 13 101 15 [1,3,14,10,6,11,12,8,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step415948 : Forces 13 101 15 [1,3,0,10,6,11,12,8,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step372798 : Forces 13 101 14 [1,3,0,10,6,11,12,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294869 : Forces 13 101 13 [1,3,0,10,6,11,12,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372798
  decide +kernel

theorem step294870 : Forces 13 101 13 [1,3,0,10,6,11,0,8,5,12,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step204089 : Forces 13 101 12 [1,3,0,10,6,11,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294869⟩, True.intro⟩, True.intro⟩, step294870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294871 : Forces 13 101 13 [1,3,0,10,6,0,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294872 : Forces 13 101 13 [1,3,12,10,6,0,11,8,5,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step415949 : Forces 13 101 15 [1,3,0,10,6,12,11,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415950 : Forces 13 101 15 [1,3,14,10,6,12,11,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step415951 : Forces 13 101 15 [1,3,0,10,6,12,11,8,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step372799 : Forces 13 101 14 [1,3,0,10,6,12,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294873 : Forces 13 101 13 [1,3,0,10,6,12,11,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372799
  decide +kernel

theorem step294874 : Forces 13 101 13 [1,3,0,10,6,0,11,8,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step204090 : Forces 13 101 12 [1,3,0,10,6,0,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294872⟩, True.intro⟩, True.intro⟩, step294873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204091 : Forces 13 101 12 [1,3,0,10,6,0,0,8,5,11,7,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step129310 : Forces 13 101 11 [1,3,0,10,6,0,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204088⟩, True.intro⟩, True.intro⟩, step204089⟩, step204090⟩, True.intro⟩, True.intro⟩, step204091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204092 : Forces 13 101 12 [1,3,0,0,6,10,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step294875 : Forces 13 101 13 [1,3,11,0,6,10,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step294876 : Forces 13 101 13 [1,3,11,12,6,10,0,8,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step449697 : Forces 13 101 18 [1,3,11,0,6,10,12,8,5,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449698 : Forces 13 101 18 [1,3,11,17,6,10,12,8,5,0,7,2] [] Required := by
  refine collision 2 4 4 7 28 ?_
  decide +kernel

theorem step449699 : Forces 13 101 18 [1,3,11,0,6,10,12,8,5,17,7,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step446129 : Forces 13 101 17 [1,3,11,0,6,10,12,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step449697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437062 : Forces 13 101 16 [1,3,11,0,6,10,12,8,5,0,7,2] [] Required := by
  refine advance 4 6 ?_ step446129
  decide +kernel

theorem step415952 : Forces 13 101 15 [1,3,11,0,6,10,12,8,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step437062
  decide +kernel

theorem step372800 : Forces 13 101 14 [1,3,11,0,6,10,12,8,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step415952
  decide +kernel

theorem step294877 : Forces 13 101 13 [1,3,11,0,6,10,12,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372800
  decide +kernel

theorem step294878 : Forces 13 101 13 [1,3,11,0,6,10,0,8,5,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step204093 : Forces 13 101 12 [1,3,11,0,6,10,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294876⟩, True.intro⟩, True.intro⟩, step294877⟩, True.intro⟩, True.intro⟩, step294878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294879 : Forces 13 101 13 [1,3,0,11,6,10,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step294880 : Forces 13 101 13 [1,3,12,11,6,10,0,8,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step415953 : Forces 13 101 15 [1,3,0,11,6,10,12,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415954 : Forces 13 101 15 [1,3,14,11,6,10,12,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415955 : Forces 13 101 15 [1,3,0,11,6,10,12,8,5,14,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step372801 : Forces 13 101 14 [1,3,0,11,6,10,12,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294881 : Forces 13 101 13 [1,3,0,11,6,10,12,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372801
  decide +kernel

theorem step294882 : Forces 13 101 13 [1,3,0,11,6,10,0,8,5,12,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step204094 : Forces 13 101 12 [1,3,0,11,6,10,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294881⟩, True.intro⟩, True.intro⟩, step294882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294883 : Forces 13 101 13 [1,3,0,0,6,10,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step294884 : Forces 13 101 13 [1,3,12,0,6,10,11,8,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step415956 : Forces 13 101 15 [1,3,0,12,6,10,11,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415957 : Forces 13 101 15 [1,3,14,12,6,10,11,8,5,0,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step415958 : Forces 13 101 15 [1,3,0,12,6,10,11,8,5,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step372802 : Forces 13 101 14 [1,3,0,12,6,10,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294885 : Forces 13 101 13 [1,3,0,12,6,10,11,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372802
  decide +kernel

theorem step294886 : Forces 13 101 13 [1,3,0,0,6,10,11,8,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step204095 : Forces 13 101 12 [1,3,0,0,6,10,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294884⟩, step294885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204096 : Forces 13 101 12 [1,3,0,0,6,10,0,8,5,11,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129311 : Forces 13 101 11 [1,3,0,0,6,10,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204093⟩, step204094⟩, True.intro⟩, True.intro⟩, step204095⟩, True.intro⟩, True.intro⟩, step204096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204097 : Forces 13 101 12 [1,3,0,0,6,0,10,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step294887 : Forces 13 101 13 [1,3,11,0,6,0,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step294888 : Forces 13 101 13 [1,3,11,12,6,0,10,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step294889 : Forces 13 101 13 [1,3,11,0,6,12,10,8,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step294890 : Forces 13 101 13 [1,3,11,0,6,0,10,8,5,12,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x3c731458a41842082102),(1428,p 0x3c63142108)] ?_
  decide +kernel

theorem step204098 : Forces 13 101 12 [1,3,11,0,6,0,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step294888⟩, True.intro⟩, step294889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294891 : Forces 13 101 13 [1,3,0,11,6,0,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step294892 : Forces 13 101 13 [1,3,12,11,6,0,10,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step294893 : Forces 13 101 13 [1,3,0,11,6,12,10,8,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step294894 : Forces 13 101 13 [1,3,0,11,6,0,10,8,5,12,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step204099 : Forces 13 101 12 [1,3,0,11,6,0,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294892⟩, True.intro⟩, True.intro⟩, step294893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294895 : Forces 13 101 13 [1,3,0,0,6,11,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step415959 : Forces 13 101 15 [1,3,12,0,6,11,10,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step415960 : Forces 13 101 15 [1,3,12,14,6,11,10,8,5,0,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step415961 : Forces 13 101 15 [1,3,12,0,6,11,10,8,5,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step372803 : Forces 13 101 14 [1,3,12,0,6,11,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step294896 : Forces 13 101 13 [1,3,12,0,6,11,10,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372803
  decide +kernel

theorem step294897 : Forces 13 101 13 [1,3,0,12,6,11,10,8,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step294898 : Forces 13 101 13 [1,3,0,0,6,11,10,8,5,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step204100 : Forces 13 101 12 [1,3,0,0,6,11,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step294895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step294896⟩, step294897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step294898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204101 : Forces 13 101 12 [1,3,0,0,6,0,10,8,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129312 : Forces 13 101 11 [1,3,0,0,6,0,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204098⟩, step204099⟩, True.intro⟩, step204100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129313 : Forces 13 101 11 [1,3,0,0,6,0,0,8,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2688e628d24418820c2)] ?_
  decide +kernel

theorem step71220 : Forces 13 101 10 [1,3,0,0,6,0,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step129308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129309⟩, step129310⟩, True.intro⟩, step129311⟩, step129312⟩, True.intro⟩, True.intro⟩, step129313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33172 : Forces 13 101 9 [1,3,0,0,6,0,0,8,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71220
  decide +kernel

theorem step33173 : Forces 13 101 9 [1,3,0,0,6,0,0,0,5,8,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x9a278c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step14658 : Forces 13 101 8 [1,3,0,0,6,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step33167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33168⟩, step33169⟩, True.intro⟩, step33170⟩, step33171⟩, step33172⟩, True.intro⟩, step33173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14659 : Forces 13 101 8 [1,3,0,0,0,6,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
