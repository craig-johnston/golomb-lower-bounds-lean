import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42498 : Forces 13 101 9 [1,0,0,0,4,0,7,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step150123 : Forces 13 101 11 [1,8,0,0,4,0,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step229063 : Forces 13 101 12 [1,8,10,0,4,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step322814 : Forces 13 101 13 [1,8,10,11,4,0,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322815 : Forces 13 101 13 [1,8,10,11,4,12,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step322816 : Forces 13 101 13 [1,8,10,11,4,0,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step322817 : Forces 13 101 13 [1,8,10,11,4,0,7,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step229064 : Forces 13 101 12 [1,8,10,11,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322815⟩, True.intro⟩, step322816⟩, True.intro⟩, step322817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229065 : Forces 13 101 12 [1,8,10,0,4,11,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step229066 : Forces 13 101 12 [1,8,10,0,4,0,7,11,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step229067 : Forces 13 101 12 [1,8,10,0,4,0,7,0,6,11,3,2] [] Required := by
  refine priced 16 [(1,p 0x992838f1cc5162906),(1,p 0x990838f1cc5162906),(1,p 0x990838f18c5162906),(1,p 0x26420e3c63142908),(1,p 0x26420e3463142908)] ?_
  decide +kernel

theorem step150124 : Forces 13 101 11 [1,8,10,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229064⟩, True.intro⟩, step229065⟩, True.intro⟩, step229066⟩, True.intro⟩, step229067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229068 : Forces 13 101 12 [1,8,0,10,4,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322818 : Forces 13 101 13 [1,8,11,10,4,0,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322819 : Forces 13 101 13 [1,8,11,10,4,12,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step322820 : Forces 13 101 13 [1,8,11,10,4,0,7,12,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step322821 : Forces 13 101 13 [1,8,11,10,4,0,7,0,6,12,3,2] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step229069 : Forces 13 101 12 [1,8,11,10,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322819⟩, True.intro⟩, step322820⟩, True.intro⟩, step322821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322822 : Forces 13 101 13 [1,8,0,10,4,11,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322823 : Forces 13 101 13 [1,8,12,10,4,11,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step322824 : Forces 13 101 13 [1,8,0,10,4,11,7,12,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step322825 : Forces 13 101 13 [1,8,0,10,4,11,7,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step229070 : Forces 13 101 12 [1,8,0,10,4,11,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322824⟩, True.intro⟩, step322825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322826 : Forces 13 101 13 [1,8,0,10,4,0,7,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step390166 : Forces 13 101 14 [1,8,12,10,4,0,7,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step390167 : Forces 13 101 14 [1,8,12,10,4,13,7,11,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step390168 : Forces 13 101 14 [1,8,12,10,4,0,7,11,6,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322827 : Forces 13 101 13 [1,8,12,10,4,0,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step390166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322828 : Forces 13 101 13 [1,8,0,10,4,12,7,11,6,0,3,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520628e34518828c2),(667,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step322829 : Forces 13 101 13 [1,8,0,10,4,0,7,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step229071 : Forces 13 101 12 [1,8,0,10,4,0,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step322826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322827⟩, True.intro⟩, True.intro⟩, step322828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229072 : Forces 13 101 12 [1,8,0,10,4,0,7,0,6,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step150125 : Forces 13 101 11 [1,8,0,10,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229069⟩, True.intro⟩, True.intro⟩, step229070⟩, True.intro⟩, step229071⟩, True.intro⟩, step229072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229073 : Forces 13 101 12 [1,8,0,0,4,10,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step322830 : Forces 13 101 13 [1,8,11,0,4,10,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322831 : Forces 13 101 13 [1,8,11,12,4,10,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step322832 : Forces 13 101 13 [1,8,11,0,4,10,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step322833 : Forces 13 101 13 [1,8,11,0,4,10,7,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step229074 : Forces 13 101 12 [1,8,11,0,4,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322832⟩, True.intro⟩, step322833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322834 : Forces 13 101 13 [1,8,0,11,4,10,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step322835 : Forces 13 101 13 [1,8,12,11,4,10,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step322836 : Forces 13 101 13 [1,8,0,11,4,10,7,12,6,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step322837 : Forces 13 101 13 [1,8,0,11,4,10,7,0,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step229075 : Forces 13 101 12 [1,8,0,11,4,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322836⟩, True.intro⟩, step322837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229076 : Forces 13 101 12 [1,8,0,0,4,10,7,11,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step229077 : Forces 13 101 12 [1,8,0,0,4,10,7,0,6,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step150126 : Forces 13 101 11 [1,8,0,0,4,10,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229074⟩, step229075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229076⟩, True.intro⟩, step229077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229078 : Forces 13 101 12 [1,8,0,0,4,0,7,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step322838 : Forces 13 101 13 [1,8,11,0,4,0,7,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step322839 : Forces 13 101 13 [1,8,11,12,4,0,7,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step322840 : Forces 13 101 13 [1,8,11,0,4,12,7,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322841 : Forces 13 101 13 [1,8,11,0,4,0,7,10,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229079 : Forces 13 101 12 [1,8,11,0,4,0,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322839⟩, True.intro⟩, step322840⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322842 : Forces 13 101 13 [1,8,0,11,4,0,7,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step322843 : Forces 13 101 13 [1,8,12,11,4,0,7,10,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step322844 : Forces 13 101 13 [1,8,0,11,4,12,7,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step322845 : Forces 13 101 13 [1,8,0,11,4,0,7,10,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229080 : Forces 13 101 12 [1,8,0,11,4,0,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322843⟩, True.intro⟩, True.intro⟩, step322844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322846 : Forces 13 101 13 [1,8,0,0,4,11,7,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step390169 : Forces 13 101 14 [1,8,12,0,4,11,7,10,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step390170 : Forces 13 101 14 [1,8,12,13,4,11,7,10,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step390171 : Forces 13 101 14 [1,8,12,0,4,11,7,10,6,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step322847 : Forces 13 101 13 [1,8,12,0,4,11,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step390169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322848 : Forces 13 101 13 [1,8,0,12,4,11,7,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step322849 : Forces 13 101 13 [1,8,0,0,4,11,7,10,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step229081 : Forces 13 101 12 [1,8,0,0,4,11,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step322846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322847⟩, step322848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229082 : Forces 13 101 12 [1,8,0,0,4,0,7,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step150127 : Forces 13 101 11 [1,8,0,0,4,0,7,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step229078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229079⟩, step229080⟩, True.intro⟩, step229081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150128 : Forces 13 101 11 [1,8,0,0,4,0,7,0,6,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step87981 : Forces 13 101 10 [1,8,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150124⟩, step150125⟩, True.intro⟩, step150126⟩, True.intro⟩, step150127⟩, True.intro⟩, step150128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42499 : Forces 13 101 9 [1,8,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87981
  decide +kernel

theorem step87982 : Forces 13 101 10 [1,0,8,0,4,0,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step229083 : Forces 13 101 12 [1,9,8,0,4,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step322850 : Forces 13 101 13 [1,9,8,11,4,0,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step322851 : Forces 13 101 13 [1,9,8,11,4,12,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step322852 : Forces 13 101 13 [1,9,8,11,4,0,7,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step322853 : Forces 13 101 13 [1,9,8,11,4,0,7,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step229084 : Forces 13 101 12 [1,9,8,11,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322851⟩, True.intro⟩, step322852⟩, True.intro⟩, step322853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229085 : Forces 13 101 12 [1,9,8,0,4,11,7,0,6,0,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step229086 : Forces 13 101 12 [1,9,8,0,4,0,7,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step229087 : Forces 13 101 12 [1,9,8,0,4,0,7,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step150129 : Forces 13 101 11 [1,9,8,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step229084⟩, True.intro⟩, step229085⟩, True.intro⟩, step229086⟩, True.intro⟩, step229087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87983 : Forces 13 101 10 [1,9,8,0,4,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150129
  decide +kernel

theorem step87984 : Forces 13 101 10 [1,0,8,9,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step150130 : Forces 13 101 11 [1,0,8,0,4,9,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step322854 : Forces 13 101 13 [1,10,8,0,4,9,7,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step322855 : Forces 13 101 13 [1,10,8,12,4,9,7,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step322856 : Forces 13 101 13 [1,10,8,0,4,9,7,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step322857 : Forces 13 101 13 [1,10,8,0,4,9,7,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step229088 : Forces 13 101 12 [1,10,8,0,4,9,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step322854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step322855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322856⟩, True.intro⟩, step322857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150131 : Forces 13 101 11 [1,10,8,0,4,9,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step229088
  decide +kernel

theorem step150132 : Forces 13 101 11 [1,0,8,10,4,9,7,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step150133 : Forces 13 101 11 [1,0,8,0,4,9,7,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step150134 : Forces 13 101 11 [1,0,8,0,4,9,7,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step87985 : Forces 13 101 10 [1,0,8,0,4,9,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150131⟩, True.intro⟩, step150132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150133⟩, True.intro⟩, step150134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87986 : Forces 13 101 10 [1,0,8,0,4,0,7,9,6,0,3,2] [] Required := by
  refine priced 9999 [(286,p 0x19314918a40c51c99262911c83162882),(285,p 0x19314918a40c51c992628f1883162882),(286,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step87987 : Forces 13 101 10 [1,0,8,0,4,0,7,0,6,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step42500 : Forces 13 101 9 [1,0,8,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87983⟩, True.intro⟩, step87984⟩, True.intro⟩, step87985⟩, True.intro⟩, step87986⟩, True.intro⟩, step87987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87988 : Forces 13 101 10 [1,0,0,8,4,0,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step229089 : Forces 13 101 12 [1,9,0,8,4,0,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step229090 : Forces 13 101 12 [1,9,11,8,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(1666,p 0x4210)] ?_
  decide +kernel

theorem step390172 : Forces 13 101 14 [1,9,0,8,4,11,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step390173 : Forces 13 101 14 [1,9,13,8,4,11,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step390174 : Forces 13 101 14 [1,9,0,8,4,11,7,13,6,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step390175 : Forces 13 101 14 [1,9,0,8,4,11,7,0,6,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step322858 : Forces 13 101 13 [1,9,0,8,4,11,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390174⟩, True.intro⟩, step390175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229091 : Forces 13 101 12 [1,9,0,8,4,11,7,0,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step322858
  decide +kernel

theorem step390176 : Forces 13 101 14 [1,9,0,8,4,0,7,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step426002 : Forces 13 101 15 [1,9,13,8,4,0,7,11,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step426003 : Forces 13 101 15 [1,9,13,8,4,14,7,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step426004 : Forces 13 101 15 [1,9,13,8,4,0,7,11,6,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step390177 : Forces 13 101 14 [1,9,13,8,4,0,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step426002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390178 : Forces 13 101 14 [1,9,0,8,4,13,7,11,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step390179 : Forces 13 101 14 [1,9,0,8,4,0,7,11,6,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322859 : Forces 13 101 13 [1,9,0,8,4,0,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step390176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390177⟩, True.intro⟩, True.intro⟩, step390178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229092 : Forces 13 101 12 [1,9,0,8,4,0,7,11,6,0,3,2] [] Required := by
  refine advance 3 5 ?_ step322859
  decide +kernel

theorem step229093 : Forces 13 101 12 [1,9,0,8,4,0,7,0,6,11,3,2] [] Required := by
  refine priced 25 [(1,p 0x32620e4c8314398834518828c2),(3,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step150135 : Forces 13 101 11 [1,9,0,8,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229090⟩, True.intro⟩, True.intro⟩, step229091⟩, True.intro⟩, step229092⟩, True.intro⟩, step229093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87989 : Forces 13 101 10 [1,9,0,8,4,0,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150135
  decide +kernel

theorem step87990 : Forces 13 101 10 [1,0,9,8,4,0,7,0,6,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87991 : Forces 13 101 10 [1,0,0,8,4,9,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(153,p 0x19314932620e250612828841079a3082),(204,p 0x19314932520e250612828841079a3082),(153,p 0x19314932520e25061282884106962882),(766,p 0x3262924c941c58e1882)] ?_
  decide +kernel

theorem step87992 : Forces 13 101 10 [1,0,0,8,4,0,7,9,6,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87993 : Forces 13 101 10 [1,0,0,8,4,0,7,0,6,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step42501 : Forces 13 101 9 [1,0,0,8,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87989⟩, step87990⟩, True.intro⟩, True.intro⟩, step87991⟩, True.intro⟩, step87992⟩, True.intro⟩, step87993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87994 : Forces 13 101 10 [1,0,0,0,4,8,7,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step229094 : Forces 13 101 12 [1,9,0,0,4,8,7,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step390180 : Forces 13 101 14 [1,9,11,0,4,8,7,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426005 : Forces 13 101 15 [1,9,11,13,4,8,7,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step426006 : Forces 13 101 15 [1,9,11,13,4,8,7,14,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step426007 : Forces 13 101 15 [1,9,11,13,4,8,7,0,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step390181 : Forces 13 101 14 [1,9,11,13,4,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step426005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426006⟩, True.intro⟩, step426007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390182 : Forces 13 101 14 [1,9,11,0,4,8,7,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step390183 : Forces 13 101 14 [1,9,11,0,4,8,7,0,6,13,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step322860 : Forces 13 101 13 [1,9,11,0,4,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step390180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390182⟩, True.intro⟩, step390183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229095 : Forces 13 101 12 [1,9,11,0,4,8,7,0,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322860
  decide +kernel

theorem step229096 : Forces 13 101 12 [1,9,0,11,4,8,7,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step390184 : Forces 13 101 14 [1,9,0,0,4,8,7,11,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step426008 : Forces 13 101 15 [1,9,13,0,4,8,7,11,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step426009 : Forces 13 101 15 [1,9,13,14,4,8,7,11,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step426010 : Forces 13 101 15 [1,9,13,0,4,8,7,11,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step390185 : Forces 13 101 14 [1,9,13,0,4,8,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step426008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step390186 : Forces 13 101 14 [1,9,0,13,4,8,7,11,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step390187 : Forces 13 101 14 [1,9,0,0,4,8,7,11,6,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322861 : Forces 13 101 13 [1,9,0,0,4,8,7,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step390184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step390185⟩, step390186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step390187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step229097 : Forces 13 101 12 [1,9,0,0,4,8,7,11,6,0,3,2] [] Required := by
  refine advance 4 6 ?_ step322861
  decide +kernel

theorem step229098 : Forces 13 101 12 [1,9,0,0,4,8,7,0,6,11,3,2] [] Required := by
  refine priced 8 [(2,p 0x890838b1c318818c2),(2,p 0x1121071618c6)] ?_
  decide +kernel

theorem step150136 : Forces 13 101 11 [1,9,0,0,4,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step229094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step229095⟩, step229096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step229097⟩, True.intro⟩, step229098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87995 : Forces 13 101 10 [1,9,0,0,4,8,7,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step150136
  decide +kernel

theorem step150137 : Forces 13 101 11 [1,0,9,0,4,8,7,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step150138 : Forces 13 101 11 [1,10,9,0,4,8,7,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step150139 : Forces 13 101 11 [1,0,9,10,4,8,7,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step150140 : Forces 13 101 11 [1,0,9,0,4,8,7,10,6,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f1883162882),(454,p 0x326292314814a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step150141 : Forces 13 101 11 [1,0,9,0,4,8,7,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87996 : Forces 13 101 10 [1,0,9,0,4,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step150137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step150138⟩, True.intro⟩, step150139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150140⟩, True.intro⟩, step150141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87997 : Forces 13 101 10 [1,0,0,9,4,8,7,0,6,0,3,2] [] Required := by
  refine priced 10002 [(153,p 0x19314932620e250612828841079a3082),(204,p 0x19314932520e250612828841079a3082),(153,p 0x19314932520e25061282884106962882),(766,p 0x3262924c941c58e1882)] ?_
  decide +kernel

theorem step87998 : Forces 13 101 10 [1,0,0,0,4,8,7,9,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87999 : Forces 13 101 10 [1,0,0,0,4,8,7,0,6,9,3,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step42502 : Forces 13 101 9 [1,0,0,0,4,8,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step87994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87995⟩, step87996⟩, step87997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87998⟩, True.intro⟩, step87999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42503 : Forces 13 101 9 [1,0,0,0,4,0,7,8,6,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x326292314816a39324c51e6962882)] ?_
  decide +kernel

theorem step42504 : Forces 13 101 9 [1,0,0,0,4,0,7,0,6,8,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19176 : Forces 13 101 8 [1,0,0,0,4,0,7,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step42498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42499⟩, step42500⟩, step42501⟩, True.intro⟩, step42502⟩, True.intro⟩, step42503⟩, True.intro⟩, step42504⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
