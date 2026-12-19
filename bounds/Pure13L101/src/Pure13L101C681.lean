import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65248 : Forces 13 101 10 [1,7,0,0,4,0,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step120014 : Forces 13 101 11 [1,7,9,0,4,0,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step120015 : Forces 13 101 11 [1,7,9,10,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step191032 : Forces 13 101 12 [1,7,9,0,4,10,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191033 : Forces 13 101 12 [1,7,9,11,4,10,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step278941 : Forces 13 101 13 [1,7,9,0,4,10,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278942 : Forces 13 101 13 [1,7,9,12,4,10,11,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step363039 : Forces 13 101 14 [1,7,9,0,4,10,11,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363040 : Forces 13 101 14 [1,7,9,13,4,10,11,12,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step363041 : Forces 13 101 14 [1,7,9,0,4,10,11,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278943 : Forces 13 101 13 [1,7,9,0,4,10,11,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step363039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278944 : Forces 13 101 13 [1,7,9,0,4,10,11,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191034 : Forces 13 101 12 [1,7,9,0,4,10,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step278941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278943⟩, True.intro⟩, step278944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191035 : Forces 13 101 12 [1,7,9,0,4,10,0,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step191036 : Forces 13 101 12 [1,7,9,0,4,10,0,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120016 : Forces 13 101 11 [1,7,9,0,4,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191033⟩, True.intro⟩, True.intro⟩, step191034⟩, step191035⟩, True.intro⟩, step191036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191037 : Forces 13 101 12 [1,7,9,0,4,0,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step191038 : Forces 13 101 12 [1,7,9,11,4,0,10,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step278945 : Forces 13 101 13 [1,7,9,0,4,11,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278946 : Forces 13 101 13 [1,7,9,12,4,11,10,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step363042 : Forces 13 101 14 [1,7,9,0,4,11,10,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363043 : Forces 13 101 14 [1,7,9,13,4,11,10,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step363044 : Forces 13 101 14 [1,7,9,0,4,11,10,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278947 : Forces 13 101 13 [1,7,9,0,4,11,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step363042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278948 : Forces 13 101 13 [1,7,9,0,4,11,10,0,6,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191039 : Forces 13 101 12 [1,7,9,0,4,11,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step278945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278947⟩, True.intro⟩, step278948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191040 : Forces 13 101 12 [1,7,9,0,4,0,10,11,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step191041 : Forces 13 101 12 [1,7,9,0,4,0,10,0,6,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step120017 : Forces 13 101 11 [1,7,9,0,4,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191038⟩, True.intro⟩, step191039⟩, True.intro⟩, step191040⟩, True.intro⟩, step191041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120018 : Forces 13 101 11 [1,7,9,0,4,0,0,10,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step120019 : Forces 13 101 11 [1,7,9,0,4,0,0,0,6,10,2,3] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step65249 : Forces 13 101 10 [1,7,9,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120015⟩, True.intro⟩, step120016⟩, step120017⟩, step120018⟩, True.intro⟩, step120019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120020 : Forces 13 101 11 [1,7,0,9,4,0,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step120021 : Forces 13 101 11 [1,7,10,9,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step191042 : Forces 13 101 12 [1,7,0,9,4,10,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191043 : Forces 13 101 12 [1,7,11,9,4,10,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step278949 : Forces 13 101 13 [1,7,0,9,4,10,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278950 : Forces 13 101 13 [1,7,12,9,4,10,11,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step278951 : Forces 13 101 13 [1,7,0,9,4,10,11,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step278952 : Forces 13 101 13 [1,7,0,9,4,10,11,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191044 : Forces 13 101 12 [1,7,0,9,4,10,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step278949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278951⟩, True.intro⟩, step278952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278953 : Forces 13 101 13 [1,7,0,9,4,10,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278954 : Forces 13 101 13 [1,7,12,9,4,10,0,11,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278955 : Forces 13 101 13 [1,7,0,9,4,10,12,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step278956 : Forces 13 101 13 [1,7,0,9,4,10,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191045 : Forces 13 101 12 [1,7,0,9,4,10,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step278953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278955⟩, True.intro⟩, True.intro⟩, step278956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191046 : Forces 13 101 12 [1,7,0,9,4,10,0,0,6,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step120022 : Forces 13 101 11 [1,7,0,9,4,10,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191044⟩, step191045⟩, True.intro⟩, step191046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191047 : Forces 13 101 12 [1,7,0,9,4,0,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step191048 : Forces 13 101 12 [1,7,11,9,4,0,10,0,6,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step278957 : Forces 13 101 13 [1,7,0,9,4,11,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278958 : Forces 13 101 13 [1,7,12,9,4,11,10,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step411144 : Forces 13 101 15 [1,7,0,9,4,11,10,12,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411145 : Forces 13 101 15 [1,7,14,9,4,11,10,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step411146 : Forces 13 101 15 [1,7,0,9,4,11,10,12,6,14,2,3] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step363045 : Forces 13 101 14 [1,7,0,9,4,11,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step411144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278959 : Forces 13 101 13 [1,7,0,9,4,11,10,12,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step363045
  decide +kernel

theorem step278960 : Forces 13 101 13 [1,7,0,9,4,11,10,0,6,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x26420e24318818c2),(1,p 0x4210)] ?_
  decide +kernel

theorem step191049 : Forces 13 101 12 [1,7,0,9,4,11,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step278957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278959⟩, True.intro⟩, step278960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278961 : Forces 13 101 13 [1,7,0,9,4,0,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278962 : Forces 13 101 13 [1,7,12,9,4,0,10,11,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step411147 : Forces 13 101 15 [1,7,0,9,4,12,10,11,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411148 : Forces 13 101 15 [1,7,14,9,4,12,10,11,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step411149 : Forces 13 101 15 [1,7,0,9,4,12,10,11,6,14,2,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step363046 : Forces 13 101 14 [1,7,0,9,4,12,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step411147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278963 : Forces 13 101 13 [1,7,0,9,4,12,10,11,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step363046
  decide +kernel

theorem step278964 : Forces 13 101 13 [1,7,0,9,4,0,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191050 : Forces 13 101 12 [1,7,0,9,4,0,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step278961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278962⟩, True.intro⟩, True.intro⟩, step278963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191051 : Forces 13 101 12 [1,7,0,9,4,0,10,0,6,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step120023 : Forces 13 101 11 [1,7,0,9,4,0,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191048⟩, True.intro⟩, True.intro⟩, step191049⟩, True.intro⟩, step191050⟩, True.intro⟩, step191051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191052 : Forces 13 101 12 [1,7,0,9,4,0,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step191053 : Forces 13 101 12 [1,7,11,9,4,0,0,10,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step278965 : Forces 13 101 13 [1,7,0,9,4,11,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278966 : Forces 13 101 13 [1,7,12,9,4,11,0,10,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278967 : Forces 13 101 13 [1,7,0,9,4,11,12,10,6,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step278968 : Forces 13 101 13 [1,7,0,9,4,11,0,10,6,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x739c18c6)] ?_
  decide +kernel

theorem step191054 : Forces 13 101 12 [1,7,0,9,4,11,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step278965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278967⟩, True.intro⟩, True.intro⟩, step278968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278969 : Forces 13 101 13 [1,7,0,9,4,0,11,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278970 : Forces 13 101 13 [1,7,12,9,4,0,11,10,6,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step278971 : Forces 13 101 13 [1,7,0,9,4,12,11,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step278972 : Forces 13 101 13 [1,7,0,9,4,0,11,10,6,12,2,3] [] Required := by
  refine priced 17 [(1,p 0x4c8314398834518828c2),(1,p 0x3c731439882c418820c2)] ?_
  decide +kernel

theorem step191055 : Forces 13 101 12 [1,7,0,9,4,0,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step278969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278970⟩, True.intro⟩, True.intro⟩, step278971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191056 : Forces 13 101 12 [1,7,0,9,4,0,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120024 : Forces 13 101 11 [1,7,0,9,4,0,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step191052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191053⟩, True.intro⟩, True.intro⟩, step191054⟩, step191055⟩, True.intro⟩, True.intro⟩, step191056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120025 : Forces 13 101 11 [1,7,0,9,4,0,0,0,6,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x65344731439882c518828c2),(1,p 0x44f34631418c6),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step65250 : Forces 13 101 10 [1,7,0,9,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120021⟩, True.intro⟩, True.intro⟩, step120022⟩, step120023⟩, step120024⟩, True.intro⟩, step120025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120026 : Forces 13 101 11 [1,7,0,0,4,9,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step191057 : Forces 13 101 12 [1,7,10,0,4,9,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191058 : Forces 13 101 12 [1,7,10,11,4,9,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step278973 : Forces 13 101 13 [1,7,10,0,4,9,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278974 : Forces 13 101 13 [1,7,10,12,4,9,11,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step278975 : Forces 13 101 13 [1,7,10,0,4,9,11,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step278976 : Forces 13 101 13 [1,7,10,0,4,9,11,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191059 : Forces 13 101 12 [1,7,10,0,4,9,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step278973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278975⟩, True.intro⟩, step278976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191060 : Forces 13 101 12 [1,7,10,0,4,9,0,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step191061 : Forces 13 101 12 [1,7,10,0,4,9,0,0,6,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120027 : Forces 13 101 11 [1,7,10,0,4,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191058⟩, True.intro⟩, True.intro⟩, step191059⟩, step191060⟩, True.intro⟩, step191061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191062 : Forces 13 101 12 [1,7,0,10,4,9,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step191063 : Forces 13 101 12 [1,7,11,10,4,9,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step278977 : Forces 13 101 13 [1,7,0,10,4,9,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278978 : Forces 13 101 13 [1,7,12,10,4,9,11,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step278979 : Forces 13 101 13 [1,7,0,10,4,9,11,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step278980 : Forces 13 101 13 [1,7,0,10,4,9,11,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step191064 : Forces 13 101 12 [1,7,0,10,4,9,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step278977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278979⟩, True.intro⟩, step278980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278981 : Forces 13 101 13 [1,7,0,10,4,9,0,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278982 : Forces 13 101 13 [1,7,12,10,4,9,0,11,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278983 : Forces 13 101 13 [1,7,0,10,4,9,12,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step278984 : Forces 13 101 13 [1,7,0,10,4,9,0,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191065 : Forces 13 101 12 [1,7,0,10,4,9,0,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step278981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278983⟩, True.intro⟩, True.intro⟩, step278984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191066 : Forces 13 101 12 [1,7,0,10,4,9,0,0,6,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120028 : Forces 13 101 11 [1,7,0,10,4,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191064⟩, step191065⟩, True.intro⟩, step191066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191067 : Forces 13 101 12 [1,7,0,0,4,9,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step191068 : Forces 13 101 12 [1,7,11,0,4,9,10,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step278985 : Forces 13 101 13 [1,7,0,11,4,9,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278986 : Forces 13 101 13 [1,7,12,11,4,9,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step411150 : Forces 13 101 15 [1,7,0,11,4,9,10,12,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411151 : Forces 13 101 15 [1,7,14,11,4,9,10,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step411152 : Forces 13 101 15 [1,7,0,11,4,9,10,12,6,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step363047 : Forces 13 101 14 [1,7,0,11,4,9,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step411150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278987 : Forces 13 101 13 [1,7,0,11,4,9,10,12,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363047
  decide +kernel

theorem step278988 : Forces 13 101 13 [1,7,0,11,4,9,10,0,6,12,2,3] [] Required := by
  refine collision 4 7 8 12 23 ?_
  decide +kernel

theorem step191069 : Forces 13 101 12 [1,7,0,11,4,9,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step278985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278987⟩, True.intro⟩, step278988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278989 : Forces 13 101 13 [1,7,0,0,4,9,10,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278990 : Forces 13 101 13 [1,7,12,0,4,9,10,11,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step411153 : Forces 13 101 15 [1,7,0,12,4,9,10,11,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411154 : Forces 13 101 15 [1,7,14,12,4,9,10,11,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step411155 : Forces 13 101 15 [1,7,0,12,4,9,10,11,6,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step363048 : Forces 13 101 14 [1,7,0,12,4,9,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step411153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278991 : Forces 13 101 13 [1,7,0,12,4,9,10,11,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363048
  decide +kernel

theorem step278992 : Forces 13 101 13 [1,7,0,0,4,9,10,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191070 : Forces 13 101 12 [1,7,0,0,4,9,10,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step278989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278990⟩, step278991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191071 : Forces 13 101 12 [1,7,0,0,4,9,10,0,6,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step120029 : Forces 13 101 11 [1,7,0,0,4,9,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191068⟩, step191069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191070⟩, True.intro⟩, step191071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191072 : Forces 13 101 12 [1,7,0,0,4,9,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step278993 : Forces 13 101 13 [1,7,11,0,4,9,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278994 : Forces 13 101 13 [1,7,11,12,4,9,0,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step411156 : Forces 13 101 15 [1,7,11,0,4,9,12,10,6,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411157 : Forces 13 101 15 [1,7,11,14,4,9,12,10,6,0,2,3] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step411158 : Forces 13 101 15 [1,7,11,0,4,9,12,10,6,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step363049 : Forces 13 101 14 [1,7,11,0,4,9,12,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step411156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278995 : Forces 13 101 13 [1,7,11,0,4,9,12,10,6,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363049
  decide +kernel

theorem step278996 : Forces 13 101 13 [1,7,11,0,4,9,0,10,6,12,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step191073 : Forces 13 101 12 [1,7,11,0,4,9,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step278993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278994⟩, True.intro⟩, True.intro⟩, step278995⟩, True.intro⟩, True.intro⟩, step278996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278997 : Forces 13 101 13 [1,7,0,11,4,9,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step278998 : Forces 13 101 13 [1,7,12,11,4,9,0,10,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step278999 : Forces 13 101 13 [1,7,0,11,4,9,12,10,6,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step279000 : Forces 13 101 13 [1,7,0,11,4,9,0,10,6,12,2,3] [] Required := by
  refine priced 10 [(1,p 0x44739839ca24318818c2),(1,p 0x44739839ca1c318818c2),(1,p 0x1e39cc1c318818c2)] ?_
  decide +kernel

theorem step191074 : Forces 13 101 12 [1,7,0,11,4,9,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step278997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278999⟩, True.intro⟩, True.intro⟩, step279000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279001 : Forces 13 101 13 [1,7,0,0,4,9,11,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279002 : Forces 13 101 13 [1,7,12,0,4,9,11,10,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step279003 : Forces 13 101 13 [1,7,0,12,4,9,11,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step279004 : Forces 13 101 13 [1,7,0,0,4,9,11,10,6,12,2,3] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step191075 : Forces 13 101 12 [1,7,0,0,4,9,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step279001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279002⟩, step279003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191076 : Forces 13 101 12 [1,7,0,0,4,9,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120030 : Forces 13 101 11 [1,7,0,0,4,9,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step191072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191073⟩, step191074⟩, True.intro⟩, True.intro⟩, step191075⟩, True.intro⟩, True.intro⟩, step191076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120031 : Forces 13 101 11 [1,7,0,0,4,9,0,0,6,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step65251 : Forces 13 101 10 [1,7,0,0,4,9,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120027⟩, step120028⟩, True.intro⟩, True.intro⟩, step120029⟩, step120030⟩, True.intro⟩, step120031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120032 : Forces 13 101 11 [1,7,0,0,4,0,9,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step191077 : Forces 13 101 12 [1,7,10,0,4,0,9,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step279005 : Forces 13 101 13 [1,7,10,11,4,0,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step279006 : Forces 13 101 13 [1,7,10,11,4,12,9,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step279007 : Forces 13 101 13 [1,7,10,11,4,0,9,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279008 : Forces 13 101 13 [1,7,10,11,4,0,9,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191078 : Forces 13 101 12 [1,7,10,11,4,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279006⟩, True.intro⟩, step279007⟩, True.intro⟩, step279008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279009 : Forces 13 101 13 [1,7,10,0,4,11,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step279010 : Forces 13 101 13 [1,7,10,12,4,11,9,0,6,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step279011 : Forces 13 101 13 [1,7,10,0,4,11,9,12,6,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step279012 : Forces 13 101 13 [1,7,10,0,4,11,9,0,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191079 : Forces 13 101 12 [1,7,10,0,4,11,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279011⟩, True.intro⟩, step279012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191080 : Forces 13 101 12 [1,7,10,0,4,0,9,11,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step191081 : Forces 13 101 12 [1,7,10,0,4,0,9,0,6,11,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step120033 : Forces 13 101 11 [1,7,10,0,4,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191078⟩, True.intro⟩, step191079⟩, True.intro⟩, step191080⟩, True.intro⟩, step191081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191082 : Forces 13 101 12 [1,7,0,10,4,0,9,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step279013 : Forces 13 101 13 [1,7,11,10,4,0,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step279014 : Forces 13 101 13 [1,7,11,10,4,12,9,0,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step279015 : Forces 13 101 13 [1,7,11,10,4,0,9,12,6,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step279016 : Forces 13 101 13 [1,7,11,10,4,0,9,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step191083 : Forces 13 101 12 [1,7,11,10,4,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279014⟩, True.intro⟩, step279015⟩, True.intro⟩, step279016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279017 : Forces 13 101 13 [1,7,0,10,4,11,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279018 : Forces 13 101 13 [1,7,12,10,4,11,9,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step363050 : Forces 13 101 14 [1,7,0,10,4,11,9,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363051 : Forces 13 101 14 [1,7,13,10,4,11,9,12,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step363052 : Forces 13 101 14 [1,7,0,10,4,11,9,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279019 : Forces 13 101 13 [1,7,0,10,4,11,9,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step363050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279020 : Forces 13 101 13 [1,7,0,10,4,11,9,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step191084 : Forces 13 101 12 [1,7,0,10,4,11,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279019⟩, True.intro⟩, step279020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279021 : Forces 13 101 13 [1,7,0,10,4,0,9,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step279022 : Forces 13 101 13 [1,7,12,10,4,0,9,11,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step279023 : Forces 13 101 13 [1,7,0,10,4,12,9,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step279024 : Forces 13 101 13 [1,7,0,10,4,0,9,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191085 : Forces 13 101 12 [1,7,0,10,4,0,9,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step279021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279022⟩, True.intro⟩, True.intro⟩, step279023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279025 : Forces 13 101 13 [1,7,0,10,4,0,9,0,6,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step279026 : Forces 13 101 13 [1,7,12,10,4,0,9,0,6,11,2,3] [] Required := by
  refine collision 2 4 8 12 22 ?_
  decide +kernel

theorem step279027 : Forces 13 101 13 [1,7,0,10,4,12,9,0,6,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step279028 : Forces 13 101 13 [1,7,0,10,4,0,9,12,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step191086 : Forces 13 101 12 [1,7,0,10,4,0,9,0,6,11,2,3] [] Required := by
  refine splitGap ?_ step279025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279026⟩, True.intro⟩, True.intro⟩, step279027⟩, True.intro⟩, step279028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120034 : Forces 13 101 11 [1,7,0,10,4,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191083⟩, True.intro⟩, True.intro⟩, step191084⟩, True.intro⟩, step191085⟩, True.intro⟩, step191086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191087 : Forces 13 101 12 [1,7,0,0,4,10,9,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step191088 : Forces 13 101 12 [1,7,11,0,4,10,9,0,6,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step279029 : Forces 13 101 13 [1,7,0,11,4,10,9,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step279030 : Forces 13 101 13 [1,7,12,11,4,10,9,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step363053 : Forces 13 101 14 [1,7,0,11,4,10,9,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step363054 : Forces 13 101 14 [1,7,13,11,4,10,9,12,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step363055 : Forces 13 101 14 [1,7,0,11,4,10,9,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279031 : Forces 13 101 13 [1,7,0,11,4,10,9,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step363053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279032 : Forces 13 101 13 [1,7,0,11,4,10,9,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191089 : Forces 13 101 12 [1,7,0,11,4,10,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step279029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279031⟩, True.intro⟩, step279032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279033 : Forces 13 101 13 [1,7,0,0,4,10,9,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279034 : Forces 13 101 13 [1,7,12,0,4,10,9,11,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step279035 : Forces 13 101 13 [1,7,0,12,4,10,9,11,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step279036 : Forces 13 101 13 [1,7,0,0,4,10,9,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step191090 : Forces 13 101 12 [1,7,0,0,4,10,9,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step279033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279034⟩, step279035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191091 : Forces 13 101 12 [1,7,0,0,4,10,9,0,6,11,2,3] [] Required := by
  refine collision 5 7 8 11 19 ?_
  decide +kernel

theorem step120035 : Forces 13 101 11 [1,7,0,0,4,10,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step191087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191088⟩, step191089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191090⟩, True.intro⟩, step191091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191092 : Forces 13 101 12 [1,7,0,0,4,0,9,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step191093 : Forces 13 101 12 [1,7,11,0,4,0,9,10,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step279037 : Forces 13 101 13 [1,7,0,11,4,0,9,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step279038 : Forces 13 101 13 [1,7,12,11,4,0,9,10,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step279039 : Forces 13 101 13 [1,7,0,11,4,12,9,10,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step279040 : Forces 13 101 13 [1,7,0,11,4,0,9,10,6,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step191094 : Forces 13 101 12 [1,7,0,11,4,0,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step279037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279038⟩, True.intro⟩, True.intro⟩, step279039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279041 : Forces 13 101 13 [1,7,0,0,4,11,9,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279042 : Forces 13 101 13 [1,7,12,0,4,11,9,10,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step279043 : Forces 13 101 13 [1,7,0,12,4,11,9,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step279044 : Forces 13 101 13 [1,7,0,0,4,11,9,10,6,12,2,3] [] Required := by
  refine collision 5 7 8 11 20 ?_
  decide +kernel

theorem step191095 : Forces 13 101 12 [1,7,0,0,4,11,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step279041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279042⟩, step279043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191096 : Forces 13 101 12 [1,7,0,0,4,0,9,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step120036 : Forces 13 101 11 [1,7,0,0,4,0,9,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step191092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191093⟩, step191094⟩, True.intro⟩, step191095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120037 : Forces 13 101 11 [1,7,0,0,4,0,9,0,6,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step65252 : Forces 13 101 10 [1,7,0,0,4,0,9,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step120032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120033⟩, step120034⟩, True.intro⟩, step120035⟩, True.intro⟩, step120036⟩, True.intro⟩, step120037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120038 : Forces 13 101 11 [1,7,0,0,4,0,0,9,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step191097 : Forces 13 101 12 [1,7,10,0,4,0,0,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step191098 : Forces 13 101 12 [1,7,10,11,4,0,0,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step191099 : Forces 13 101 12 [1,7,10,0,4,11,0,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step279045 : Forces 13 101 13 [1,7,10,0,4,0,11,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step279046 : Forces 13 101 13 [1,7,10,12,4,0,11,9,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step363056 : Forces 13 101 14 [1,7,10,0,4,12,11,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363057 : Forces 13 101 14 [1,7,10,13,4,12,11,9,6,0,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step363058 : Forces 13 101 14 [1,7,10,0,4,12,11,9,6,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step279047 : Forces 13 101 13 [1,7,10,0,4,12,11,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step363056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279048 : Forces 13 101 13 [1,7,10,0,4,0,11,9,6,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step191100 : Forces 13 101 12 [1,7,10,0,4,0,11,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step279045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279046⟩, True.intro⟩, step279047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191101 : Forces 13 101 12 [1,7,10,0,4,0,0,9,6,11,2,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step120039 : Forces 13 101 11 [1,7,10,0,4,0,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step191097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191098⟩, True.intro⟩, step191099⟩, step191100⟩, True.intro⟩, True.intro⟩, step191101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191102 : Forces 13 101 12 [1,7,0,10,4,0,0,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step191103 : Forces 13 101 12 [1,7,11,10,4,0,0,9,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482689062873103186)] ?_
  decide +kernel

theorem step191104 : Forces 13 101 12 [1,7,0,10,4,11,0,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step279049 : Forces 13 101 13 [1,7,0,10,4,0,11,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step279050 : Forces 13 101 13 [1,7,12,10,4,0,11,9,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step279051 : Forces 13 101 13 [1,7,0,10,4,12,11,9,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step279052 : Forces 13 101 13 [1,7,0,10,4,0,11,9,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step191105 : Forces 13 101 12 [1,7,0,10,4,0,11,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step279049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279050⟩, True.intro⟩, True.intro⟩, step279051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191106 : Forces 13 101 12 [1,7,0,10,4,0,0,9,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step120040 : Forces 13 101 11 [1,7,0,10,4,0,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step191102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191103⟩, True.intro⟩, True.intro⟩, step191104⟩, step191105⟩, True.intro⟩, True.intro⟩, step191106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191107 : Forces 13 101 12 [1,7,0,0,4,10,0,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step279053 : Forces 13 101 13 [1,7,11,0,4,10,0,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279054 : Forces 13 101 13 [1,7,11,12,4,10,0,9,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step363059 : Forces 13 101 14 [1,7,11,0,4,10,12,9,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step363060 : Forces 13 101 14 [1,7,11,13,4,10,12,9,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step363061 : Forces 13 101 14 [1,7,11,0,4,10,12,9,6,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step279055 : Forces 13 101 13 [1,7,11,0,4,10,12,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step363059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279056 : Forces 13 101 13 [1,7,11,0,4,10,0,9,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191108 : Forces 13 101 12 [1,7,11,0,4,10,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step279053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279054⟩, True.intro⟩, True.intro⟩, step279055⟩, True.intro⟩, True.intro⟩, step279056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191109 : Forces 13 101 12 [1,7,0,11,4,10,0,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step279057 : Forces 13 101 13 [1,7,0,0,4,10,11,9,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step279058 : Forces 13 101 13 [1,7,12,0,4,10,11,9,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step279059 : Forces 13 101 13 [1,7,0,12,4,10,11,9,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step279060 : Forces 13 101 13 [1,7,0,0,4,10,11,9,6,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step191110 : Forces 13 101 12 [1,7,0,0,4,10,11,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step279057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step279058⟩, step279059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191111 : Forces 13 101 12 [1,7,0,0,4,10,0,9,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step120041 : Forces 13 101 11 [1,7,0,0,4,10,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step191107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191108⟩, step191109⟩, True.intro⟩, True.intro⟩, step191110⟩, True.intro⟩, True.intro⟩, step191111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191112 : Forces 13 101 12 [1,7,0,0,4,0,10,9,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step191113 : Forces 13 101 12 [1,7,11,0,4,0,10,9,6,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step191114 : Forces 13 101 12 [1,7,0,11,4,0,10,9,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step191115 : Forces 13 101 12 [1,7,0,0,4,11,10,9,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step191116 : Forces 13 101 12 [1,7,0,0,4,0,10,9,6,11,2,3] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step120042 : Forces 13 101 11 [1,7,0,0,4,0,10,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step191112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step191113⟩, step191114⟩, True.intro⟩, step191115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120043 : Forces 13 101 11 [1,7,0,0,4,0,0,9,6,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65253 : Forces 13 101 10 [1,7,0,0,4,0,0,9,6,0,2,3] [] Required := by
  refine splitGap ?_ step120038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120039⟩, step120040⟩, True.intro⟩, step120041⟩, step120042⟩, True.intro⟩, True.intro⟩, step120043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65254 : Forces 13 101 10 [1,7,0,0,4,0,0,0,6,9,2,3] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step30828 : Forces 13 101 9 [1,7,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step65248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65249⟩, step65250⟩, True.intro⟩, step65251⟩, step65252⟩, step65253⟩, True.intro⟩, step65254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14088 : Forces 13 101 8 [1,7,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30828
  decide +kernel

end Pure13L101
