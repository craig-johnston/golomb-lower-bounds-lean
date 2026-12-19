import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30778 : Forces 13 101 9 [1,0,0,0,4,0,6,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step119897 : Forces 13 101 11 [1,8,0,0,4,0,6,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step190825 : Forces 13 101 12 [1,8,10,0,4,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step278740 : Forces 13 101 13 [1,8,10,11,4,0,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step278741 : Forces 13 101 13 [1,8,10,11,4,12,6,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step278742 : Forces 13 101 13 [1,8,10,11,4,0,6,12,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278743 : Forces 13 101 13 [1,8,10,11,4,0,6,0,7,12,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step190826 : Forces 13 101 12 [1,8,10,11,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step278740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278741⟩, True.intro⟩, step278742⟩, True.intro⟩, step278743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278744 : Forces 13 101 13 [1,8,10,0,4,11,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278745 : Forces 13 101 13 [1,8,10,12,4,11,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step278746 : Forces 13 101 13 [1,8,10,0,4,11,6,12,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278747 : Forces 13 101 13 [1,8,10,0,4,11,6,0,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190827 : Forces 13 101 12 [1,8,10,0,4,11,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step278744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278746⟩, True.intro⟩, step278747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190828 : Forces 13 101 12 [1,8,10,0,4,0,6,11,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step190829 : Forces 13 101 12 [1,8,10,0,4,0,6,0,7,11,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step119898 : Forces 13 101 11 [1,8,10,0,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190826⟩, True.intro⟩, step190827⟩, True.intro⟩, step190828⟩, True.intro⟩, step190829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190830 : Forces 13 101 12 [1,8,0,10,4,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278748 : Forces 13 101 13 [1,8,11,10,4,0,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step278749 : Forces 13 101 13 [1,8,11,10,4,12,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step278750 : Forces 13 101 13 [1,8,11,10,4,0,6,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step278751 : Forces 13 101 13 [1,8,11,10,4,0,6,0,7,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190831 : Forces 13 101 12 [1,8,11,10,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step278748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278749⟩, True.intro⟩, step278750⟩, True.intro⟩, step278751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278752 : Forces 13 101 13 [1,8,0,10,4,11,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278753 : Forces 13 101 13 [1,8,12,10,4,11,6,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step278754 : Forces 13 101 13 [1,8,0,10,4,11,6,12,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step278755 : Forces 13 101 13 [1,8,0,10,4,11,6,0,7,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190832 : Forces 13 101 12 [1,8,0,10,4,11,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step278752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278754⟩, True.intro⟩, step278755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278756 : Forces 13 101 13 [1,8,0,10,4,0,6,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step362969 : Forces 13 101 14 [1,8,12,10,4,0,6,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step362970 : Forces 13 101 14 [1,8,12,10,4,13,6,11,7,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step362971 : Forces 13 101 14 [1,8,12,10,4,0,6,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step278757 : Forces 13 101 13 [1,8,12,10,4,0,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step362969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278758 : Forces 13 101 13 [1,8,0,10,4,12,6,11,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step278759 : Forces 13 101 13 [1,8,0,10,4,0,6,11,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190833 : Forces 13 101 12 [1,8,0,10,4,0,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step278756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278757⟩, True.intro⟩, True.intro⟩, step278758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190834 : Forces 13 101 12 [1,8,0,10,4,0,6,0,7,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step119899 : Forces 13 101 11 [1,8,0,10,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190831⟩, True.intro⟩, True.intro⟩, step190832⟩, True.intro⟩, step190833⟩, True.intro⟩, step190834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190835 : Forces 13 101 12 [1,8,0,0,4,10,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step190836 : Forces 13 101 12 [1,8,11,0,4,10,6,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step278760 : Forces 13 101 13 [1,8,0,11,4,10,6,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278761 : Forces 13 101 13 [1,8,12,11,4,10,6,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step278762 : Forces 13 101 13 [1,8,0,11,4,10,6,12,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step278763 : Forces 13 101 13 [1,8,0,11,4,10,6,0,7,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190837 : Forces 13 101 12 [1,8,0,11,4,10,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step278760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278762⟩, True.intro⟩, step278763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278764 : Forces 13 101 13 [1,8,0,0,4,10,6,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278765 : Forces 13 101 13 [1,8,12,0,4,10,6,11,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step278766 : Forces 13 101 13 [1,8,0,12,4,10,6,11,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step278767 : Forces 13 101 13 [1,8,0,0,4,10,6,11,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190838 : Forces 13 101 12 [1,8,0,0,4,10,6,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step278764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278765⟩, step278766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190839 : Forces 13 101 12 [1,8,0,0,4,10,6,0,7,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119900 : Forces 13 101 11 [1,8,0,0,4,10,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190836⟩, step190837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190838⟩, True.intro⟩, step190839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190840 : Forces 13 101 12 [1,8,0,0,4,0,6,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step278768 : Forces 13 101 13 [1,8,11,0,4,0,6,10,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278769 : Forces 13 101 13 [1,8,11,12,4,0,6,10,7,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step278770 : Forces 13 101 13 [1,8,11,0,4,12,6,10,7,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step278771 : Forces 13 101 13 [1,8,11,0,4,0,6,10,7,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step190841 : Forces 13 101 12 [1,8,11,0,4,0,6,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step278768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278769⟩, True.intro⟩, step278770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190842 : Forces 13 101 12 [1,8,0,11,4,0,6,10,7,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step190843 : Forces 13 101 12 [1,8,0,0,4,11,6,10,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step190844 : Forces 13 101 12 [1,8,0,0,4,0,6,10,7,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119901 : Forces 13 101 11 [1,8,0,0,4,0,6,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step190840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190841⟩, step190842⟩, True.intro⟩, step190843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119902 : Forces 13 101 11 [1,8,0,0,4,0,6,0,7,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step65180 : Forces 13 101 10 [1,8,0,0,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step119897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119898⟩, step119899⟩, True.intro⟩, step119900⟩, True.intro⟩, step119901⟩, True.intro⟩, step119902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30779 : Forces 13 101 9 [1,8,0,0,4,0,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65180
  decide +kernel

theorem step65181 : Forces 13 101 10 [1,0,8,0,4,0,6,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step190845 : Forces 13 101 12 [1,9,8,0,4,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190846 : Forces 13 101 12 [1,9,8,11,4,0,6,0,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step190847 : Forces 13 101 12 [1,9,8,0,4,11,6,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step190848 : Forces 13 101 12 [1,9,8,0,4,0,6,11,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step190849 : Forces 13 101 12 [1,9,8,0,4,0,6,0,7,11,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step119903 : Forces 13 101 11 [1,9,8,0,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190846⟩, True.intro⟩, step190847⟩, True.intro⟩, step190848⟩, True.intro⟩, step190849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65182 : Forces 13 101 10 [1,9,8,0,4,0,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119903
  decide +kernel

theorem step65183 : Forces 13 101 10 [1,0,8,9,4,0,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step119904 : Forces 13 101 11 [1,0,8,0,4,9,6,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119905 : Forces 13 101 11 [1,10,8,0,4,9,6,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step119906 : Forces 13 101 11 [1,0,8,10,4,9,6,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step119907 : Forces 13 101 11 [1,0,8,0,4,9,6,10,7,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119908 : Forces 13 101 11 [1,0,8,0,4,9,6,0,7,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step65184 : Forces 13 101 10 [1,0,8,0,4,9,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step119904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119905⟩, True.intro⟩, step119906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119907⟩, True.intro⟩, step119908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65185 : Forces 13 101 10 [1,0,8,0,4,0,6,9,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step65186 : Forces 13 101 10 [1,0,8,0,4,0,6,0,7,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step30780 : Forces 13 101 9 [1,0,8,0,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65182⟩, True.intro⟩, step65183⟩, True.intro⟩, step65184⟩, True.intro⟩, step65185⟩, True.intro⟩, step65186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65187 : Forces 13 101 10 [1,0,0,8,4,0,6,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step190850 : Forces 13 101 12 [1,9,0,8,4,0,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190851 : Forces 13 101 12 [1,9,11,8,4,0,6,0,7,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x32629264b41c99262873103986),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step190852 : Forces 13 101 12 [1,9,0,8,4,11,6,0,7,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0xc98a499310712830941442083c618830c2),(151,p 0x3262924c941c420c2c418820c2),(606,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step190853 : Forces 13 101 12 [1,9,0,8,4,0,6,11,7,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step190854 : Forces 13 101 12 [1,9,0,8,4,0,6,0,7,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step119909 : Forces 13 101 11 [1,9,0,8,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190851⟩, True.intro⟩, True.intro⟩, step190852⟩, True.intro⟩, step190853⟩, True.intro⟩, step190854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65188 : Forces 13 101 10 [1,9,0,8,4,0,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119909
  decide +kernel

theorem step65189 : Forces 13 101 10 [1,0,9,8,4,0,6,0,7,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step65190 : Forces 13 101 10 [1,0,0,8,4,9,6,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65191 : Forces 13 101 10 [1,0,0,8,4,0,6,9,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step65192 : Forces 13 101 10 [1,0,0,8,4,0,6,0,7,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x5c941c88e62873105922082)] ?_
  decide +kernel

theorem step30781 : Forces 13 101 9 [1,0,0,8,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65188⟩, step65189⟩, True.intro⟩, True.intro⟩, step65190⟩, True.intro⟩, step65191⟩, True.intro⟩, step65192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65193 : Forces 13 101 10 [1,0,0,0,4,8,6,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step190855 : Forces 13 101 12 [1,9,0,0,4,8,6,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step362972 : Forces 13 101 14 [1,9,11,0,4,8,6,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362973 : Forces 13 101 14 [1,9,11,13,4,8,6,0,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step362974 : Forces 13 101 14 [1,9,11,0,4,8,6,13,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step362975 : Forces 13 101 14 [1,9,11,0,4,8,6,0,7,13,2,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step278772 : Forces 13 101 13 [1,9,11,0,4,8,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step362972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362974⟩, True.intro⟩, step362975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190856 : Forces 13 101 12 [1,9,11,0,4,8,6,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278772
  decide +kernel

theorem step190857 : Forces 13 101 12 [1,9,0,11,4,8,6,0,7,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0xc98a499310712830941442083c618830c2),(151,p 0x3262924c941c420c2c418820c2),(606,p 0x193149264a0e2c318818c2)] ?_
  decide +kernel

theorem step190858 : Forces 13 101 12 [1,9,0,0,4,8,6,11,7,0,2,3] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step190859 : Forces 13 101 12 [1,9,0,0,4,8,6,0,7,11,2,3] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step119910 : Forces 13 101 11 [1,9,0,0,4,8,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step190855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190856⟩, step190857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190858⟩, True.intro⟩, step190859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65194 : Forces 13 101 10 [1,9,0,0,4,8,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119910
  decide +kernel

theorem step119911 : Forces 13 101 11 [1,0,9,0,4,8,6,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step362976 : Forces 13 101 14 [1,10,9,0,4,8,6,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362977 : Forces 13 101 14 [1,10,9,13,4,8,6,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step362978 : Forces 13 101 14 [1,10,9,0,4,8,6,13,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step362979 : Forces 13 101 14 [1,10,9,0,4,8,6,0,7,13,2,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step278773 : Forces 13 101 13 [1,10,9,0,4,8,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step362976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362978⟩, True.intro⟩, step362979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190860 : Forces 13 101 12 [1,10,9,0,4,8,6,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step278773
  decide +kernel

theorem step119912 : Forces 13 101 11 [1,10,9,0,4,8,6,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step190860
  decide +kernel

theorem step119913 : Forces 13 101 11 [1,0,9,10,4,8,6,0,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step119914 : Forces 13 101 11 [1,0,9,0,4,8,6,10,7,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119915 : Forces 13 101 11 [1,0,9,0,4,8,6,0,7,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65195 : Forces 13 101 10 [1,0,9,0,4,8,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step119911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119912⟩, True.intro⟩, step119913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119914⟩, True.intro⟩, step119915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65196 : Forces 13 101 10 [1,0,0,9,4,8,6,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step65197 : Forces 13 101 10 [1,0,0,0,4,8,6,9,7,0,2,3] [] Required := by
  refine priced 10002 [(247,p 0x64c524629031471e69a3082),(123,p 0x32629231481e69a3082),(247,p 0x32629231481e6962882),(618,p 0x1931491658e1882)] ?_
  decide +kernel

theorem step65198 : Forces 13 101 10 [1,0,0,0,4,8,6,0,7,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30782 : Forces 13 101 9 [1,0,0,0,4,8,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65194⟩, step65195⟩, step65196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65197⟩, True.intro⟩, step65198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30783 : Forces 13 101 9 [1,0,0,0,4,0,6,8,7,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step30784 : Forces 13 101 9 [1,0,0,0,4,0,6,0,7,8,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step14077 : Forces 13 101 8 [1,0,0,0,4,0,6,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30779⟩, step30780⟩, step30781⟩, True.intro⟩, step30782⟩, True.intro⟩, step30783⟩, True.intro⟩, step30784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30785 : Forces 13 101 9 [1,0,0,0,4,0,6,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step30786 : Forces 13 101 9 [1,8,0,0,4,0,6,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step119916 : Forces 13 101 11 [1,0,8,0,4,0,6,0,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step119917 : Forces 13 101 11 [1,10,8,0,4,0,6,0,0,7,2,3] [] Required := by
  refine priced 10001 [(1429,p 0x32990838f1cc5162906),(1428,p 0x2a890838f18c5162106)] ?_
  decide +kernel

theorem step119918 : Forces 13 101 11 [1,0,8,10,4,0,6,0,0,7,2,3] [] Required := by
  refine priced 10002 [(182,p 0xcb2620e44831439881cc3162882),(409,p 0xcb2520e44831439881cc3162882),(182,p 0xcb2520e448314398818c3162882),(272,p 0x32990838f18c5122082),(546,p 0x26890838f18c50e1882)] ?_
  decide +kernel

theorem step119919 : Forces 13 101 11 [1,0,8,0,4,10,6,0,0,7,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x653210710830d14830e1882),(208,p 0x653210710830910830e1882),(625,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step190861 : Forces 13 101 12 [1,0,8,0,4,0,6,10,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step190862 : Forces 13 101 12 [1,11,8,0,4,0,6,10,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step190863 : Forces 13 101 12 [1,0,8,11,4,0,6,10,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step190864 : Forces 13 101 12 [1,0,8,0,4,11,6,10,0,7,2,3] [] Required := by
  refine priced 10001 [(1667,p 0xc92940d14830e1882),(555,p 0x14948b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step190865 : Forces 13 101 12 [1,0,8,0,4,0,6,10,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step119920 : Forces 13 101 11 [1,0,8,0,4,0,6,10,0,7,2,3] [] Required := by
  refine splitGap ?_ step190861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190862⟩, True.intro⟩, step190863⟩, True.intro⟩, step190864⟩, True.intro⟩, True.intro⟩, step190865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119921 : Forces 13 101 11 [1,0,8,0,4,0,6,0,10,7,2,3] [] Required := by
  refine priced 10001 [(588,p 0x54941c78e628d14830e1882),(1177,p 0x54941c78e628b14830e1882),(588,p 0x44841c78e628b14830e1882)] ?_
  decide +kernel

theorem step65199 : Forces 13 101 10 [1,0,8,0,4,0,6,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step119916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119917⟩, True.intro⟩, step119918⟩, True.intro⟩, step119919⟩, True.intro⟩, step119920⟩, step119921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30787 : Forces 13 101 9 [1,0,8,0,4,0,6,0,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step65199
  decide +kernel

theorem step30788 : Forces 13 101 9 [1,0,0,8,4,0,6,0,0,7,2,3] [] Required := by
  refine collision 3 5 9 12 12 ?_
  decide +kernel

theorem step30789 : Forces 13 101 9 [1,0,0,0,4,8,6,0,0,7,2,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step30790 : Forces 13 101 9 [1,0,0,0,4,0,6,8,0,7,2,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939320c51e6962882),(715,p 0x12948d18c51238a1082),(1428,p 0x18c61238a1082),(714,p 0x18c6)] ?_
  decide +kernel

theorem step30791 : Forces 13 101 9 [1,0,0,0,4,0,6,0,8,7,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step14078 : Forces 13 101 8 [1,0,0,0,4,0,6,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step30785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30786⟩, step30787⟩, step30788⟩, True.intro⟩, step30789⟩, True.intro⟩, step30790⟩, step30791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14079 : Forces 13 101 8 [1,0,0,0,4,0,0,6,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step65200 : Forces 13 101 10 [1,7,0,0,4,0,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step119922 : Forces 13 101 11 [1,7,9,0,4,0,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step119923 : Forces 13 101 11 [1,7,9,10,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6592d282689062873103186),(1,p 0x32c9694134483143188)] ?_
  decide +kernel

theorem step190866 : Forces 13 101 12 [1,7,9,0,4,10,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step190867 : Forces 13 101 12 [1,7,9,11,4,10,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step190868 : Forces 13 101 12 [1,7,9,0,4,10,11,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step190869 : Forces 13 101 12 [1,7,9,0,4,10,0,6,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step190870 : Forces 13 101 12 [1,7,9,0,4,10,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119924 : Forces 13 101 11 [1,7,9,0,4,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step190866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190867⟩, True.intro⟩, True.intro⟩, step190868⟩, True.intro⟩, step190869⟩, step190870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119925 : Forces 13 101 11 [1,7,9,0,4,0,10,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step119926 : Forces 13 101 11 [1,7,9,0,4,0,0,6,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step119927 : Forces 13 101 11 [1,7,9,0,4,0,0,6,0,10,2,3] [] Required := by
  refine priced 10002 [(667,p 0xc98941344831468a41852082902),(1333,p 0x99294113463142908),(1333,p 0x1294913463142108)] ?_
  decide +kernel

theorem step65201 : Forces 13 101 10 [1,7,9,0,4,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119923⟩, True.intro⟩, step119924⟩, step119925⟩, True.intro⟩, step119926⟩, step119927⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
