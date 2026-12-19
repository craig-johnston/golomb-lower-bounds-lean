import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step43002 : Forces 13 101 9 [1,0,0,0,7,0,4,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step151912 : Forces 13 101 11 [1,8,0,0,7,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step232192 : Forces 13 101 12 [1,8,10,0,7,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step232193 : Forces 13 101 12 [1,8,10,11,7,0,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step232194 : Forces 13 101 12 [1,8,10,0,7,11,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step326837 : Forces 13 101 13 [1,8,10,0,7,0,4,11,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step326838 : Forces 13 101 13 [1,8,10,12,7,0,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step326839 : Forces 13 101 13 [1,8,10,0,7,12,4,11,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step326840 : Forces 13 101 13 [1,8,10,0,7,0,4,11,6,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step232195 : Forces 13 101 12 [1,8,10,0,7,0,4,11,6,0,3,2] [] Required := by
  refine splitGap ?_ step326837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326838⟩, True.intro⟩, step326839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232196 : Forces 13 101 12 [1,8,10,0,7,0,4,0,6,11,3,2] [] Required := by
  refine priced 10002 [(417,p 0x264a0e3c731458a41842082102),(833,p 0x992838f1cc5162106),(833,p 0x990838f1cc5162106),(834,p 0x26420e1cc6162106)] ?_
  decide +kernel

theorem step151913 : Forces 13 101 11 [1,8,10,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232193⟩, True.intro⟩, step232194⟩, True.intro⟩, step232195⟩, True.intro⟩, step232196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232197 : Forces 13 101 12 [1,8,0,10,7,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326841 : Forces 13 101 13 [1,8,11,10,7,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326842 : Forces 13 101 13 [1,8,11,10,7,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step392999 : Forces 13 101 14 [1,8,11,10,7,0,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step393000 : Forces 13 101 14 [1,8,11,10,7,13,4,12,6,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step393001 : Forces 13 101 14 [1,8,11,10,7,0,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326843 : Forces 13 101 13 [1,8,11,10,7,0,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step392999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393000⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326844 : Forces 13 101 13 [1,8,11,10,7,0,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232198 : Forces 13 101 12 [1,8,11,10,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326842⟩, True.intro⟩, step326843⟩, True.intro⟩, step326844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326845 : Forces 13 101 13 [1,8,0,10,7,11,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326846 : Forces 13 101 13 [1,8,12,10,7,11,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step326847 : Forces 13 101 13 [1,8,0,10,7,11,4,12,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step326848 : Forces 13 101 13 [1,8,0,10,7,11,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step232199 : Forces 13 101 12 [1,8,0,10,7,11,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326847⟩, True.intro⟩, step326848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232200 : Forces 13 101 12 [1,8,0,10,7,0,4,11,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step232201 : Forces 13 101 12 [1,8,0,10,7,0,4,0,6,11,3,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step151914 : Forces 13 101 11 [1,8,0,10,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232198⟩, True.intro⟩, True.intro⟩, step232199⟩, True.intro⟩, step232200⟩, True.intro⟩, step232201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232202 : Forces 13 101 12 [1,8,0,0,7,10,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step326849 : Forces 13 101 13 [1,8,11,0,7,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326850 : Forces 13 101 13 [1,8,11,12,7,10,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step393002 : Forces 13 101 14 [1,8,11,0,7,10,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step393003 : Forces 13 101 14 [1,8,11,13,7,10,4,12,6,0,3,2] [] Required := by
  refine collision 1 4 5 9 32 ?_
  decide +kernel

theorem step393004 : Forces 13 101 14 [1,8,11,0,7,10,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326851 : Forces 13 101 13 [1,8,11,0,7,10,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step393002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326852 : Forces 13 101 13 [1,8,11,0,7,10,4,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232203 : Forces 13 101 12 [1,8,11,0,7,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326850⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326851⟩, True.intro⟩, step326852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326853 : Forces 13 101 13 [1,8,0,11,7,10,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step326854 : Forces 13 101 13 [1,8,12,11,7,10,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step326855 : Forces 13 101 13 [1,8,0,11,7,10,4,12,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step326856 : Forces 13 101 13 [1,8,0,11,7,10,4,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232204 : Forces 13 101 12 [1,8,0,11,7,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326855⟩, True.intro⟩, step326856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232205 : Forces 13 101 12 [1,8,0,0,7,10,4,11,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step232206 : Forces 13 101 12 [1,8,0,0,7,10,4,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151915 : Forces 13 101 11 [1,8,0,0,7,10,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232203⟩, step232204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232205⟩, True.intro⟩, step232206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232207 : Forces 13 101 12 [1,8,0,0,7,0,4,10,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step232208 : Forces 13 101 12 [1,8,11,0,7,0,4,10,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step326857 : Forces 13 101 13 [1,8,0,11,7,0,4,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step326858 : Forces 13 101 13 [1,8,12,11,7,0,4,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step326859 : Forces 13 101 13 [1,8,0,11,7,12,4,10,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step326860 : Forces 13 101 13 [1,8,0,11,7,0,4,10,6,12,3,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step232209 : Forces 13 101 12 [1,8,0,11,7,0,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step326857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326858⟩, True.intro⟩, True.intro⟩, step326859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326861 : Forces 13 101 13 [1,8,0,0,7,11,4,10,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step326862 : Forces 13 101 13 [1,8,12,0,7,11,4,10,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step326863 : Forces 13 101 13 [1,8,0,12,7,11,4,10,6,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e3c718838c2),(500,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step326864 : Forces 13 101 13 [1,8,0,0,7,11,4,10,6,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step232210 : Forces 13 101 12 [1,8,0,0,7,11,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step326861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326862⟩, step326863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232211 : Forces 13 101 12 [1,8,0,0,7,0,4,10,6,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step151916 : Forces 13 101 11 [1,8,0,0,7,0,4,10,6,0,3,2] [] Required := by
  refine splitGap ?_ step232207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232208⟩, step232209⟩, True.intro⟩, step232210⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151917 : Forces 13 101 11 [1,8,0,0,7,0,4,0,6,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89341 : Forces 13 101 10 [1,8,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151913⟩, step151914⟩, True.intro⟩, step151915⟩, True.intro⟩, step151916⟩, True.intro⟩, step151917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43003 : Forces 13 101 9 [1,8,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89341
  decide +kernel

theorem step89342 : Forces 13 101 10 [1,0,8,0,7,0,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step232212 : Forces 13 101 12 [1,9,8,0,7,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step232213 : Forces 13 101 12 [1,9,8,11,7,0,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step232214 : Forces 13 101 12 [1,9,8,0,7,11,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step232215 : Forces 13 101 12 [1,9,8,0,7,0,4,11,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step232216 : Forces 13 101 12 [1,9,8,0,7,0,4,0,6,11,3,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step151918 : Forces 13 101 11 [1,9,8,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step232213⟩, True.intro⟩, step232214⟩, True.intro⟩, step232215⟩, True.intro⟩, step232216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89343 : Forces 13 101 10 [1,9,8,0,7,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151918
  decide +kernel

theorem step151919 : Forces 13 101 11 [1,0,8,9,7,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step326865 : Forces 13 101 13 [1,10,8,9,7,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326866 : Forces 13 101 13 [1,10,8,9,7,12,4,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step326867 : Forces 13 101 13 [1,10,8,9,7,0,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step326868 : Forces 13 101 13 [1,10,8,9,7,0,4,0,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232217 : Forces 13 101 12 [1,10,8,9,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326866⟩, True.intro⟩, step326867⟩, True.intro⟩, step326868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151920 : Forces 13 101 11 [1,10,8,9,7,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232217
  decide +kernel

theorem step151921 : Forces 13 101 11 [1,0,8,9,7,10,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step151922 : Forces 13 101 11 [1,0,8,9,7,0,4,10,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step151923 : Forces 13 101 11 [1,0,8,9,7,0,4,0,6,10,3,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step89344 : Forces 13 101 10 [1,0,8,9,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151921⟩, True.intro⟩, step151922⟩, True.intro⟩, step151923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151924 : Forces 13 101 11 [1,0,8,0,7,9,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step326869 : Forces 13 101 13 [1,10,8,0,7,9,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step326870 : Forces 13 101 13 [1,10,8,12,7,9,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step326871 : Forces 13 101 13 [1,10,8,0,7,9,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step326872 : Forces 13 101 13 [1,10,8,0,7,9,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step232218 : Forces 13 101 12 [1,10,8,0,7,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326871⟩, True.intro⟩, step326872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151925 : Forces 13 101 11 [1,10,8,0,7,9,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232218
  decide +kernel

theorem step151926 : Forces 13 101 11 [1,0,8,10,7,9,4,0,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step151927 : Forces 13 101 11 [1,0,8,0,7,9,4,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step151928 : Forces 13 101 11 [1,0,8,0,7,9,4,0,6,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step89345 : Forces 13 101 10 [1,0,8,0,7,9,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151925⟩, True.intro⟩, step151926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151927⟩, True.intro⟩, step151928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89346 : Forces 13 101 10 [1,0,8,0,7,0,4,9,6,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step89347 : Forces 13 101 10 [1,0,8,0,7,0,4,0,6,9,3,2] [] Required := by
  refine priced 10001 [(139,p 0x64a41c78e628d1483162882),(555,p 0x64941c78e628d14830e1882),(417,p 0x4c841c78e628d14830e1882),(695,p 0x4c841c78e628b14830e1882),(555,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step43004 : Forces 13 101 9 [1,0,8,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89343⟩, True.intro⟩, step89344⟩, True.intro⟩, step89345⟩, True.intro⟩, step89346⟩, True.intro⟩, step89347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89348 : Forces 13 101 10 [1,0,0,8,7,0,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step232219 : Forces 13 101 12 [1,9,0,8,7,0,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326873 : Forces 13 101 13 [1,9,11,8,7,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326874 : Forces 13 101 13 [1,9,11,8,7,12,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step393005 : Forces 13 101 14 [1,9,11,8,7,0,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step393006 : Forces 13 101 14 [1,9,11,8,7,13,4,12,6,0,3,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step393007 : Forces 13 101 14 [1,9,11,8,7,0,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326875 : Forces 13 101 13 [1,9,11,8,7,0,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step393005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326876 : Forces 13 101 13 [1,9,11,8,7,0,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step232220 : Forces 13 101 12 [1,9,11,8,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326874⟩, True.intro⟩, step326875⟩, True.intro⟩, step326876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232221 : Forces 13 101 12 [1,9,0,8,7,11,4,0,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step232222 : Forces 13 101 12 [1,9,0,8,7,0,4,11,6,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step326877 : Forces 13 101 13 [1,9,0,8,7,0,4,0,6,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step326878 : Forces 13 101 13 [1,9,12,8,7,0,4,0,6,11,3,2] [] Required := by
  refine collision 0 3 8 12 22 ?_
  decide +kernel

theorem step326879 : Forces 13 101 13 [1,9,0,8,7,12,4,0,6,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step326880 : Forces 13 101 13 [1,9,0,8,7,0,4,12,6,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step232223 : Forces 13 101 12 [1,9,0,8,7,0,4,0,6,11,3,2] [] Required := by
  refine splitGap ?_ step326877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326878⟩, True.intro⟩, True.intro⟩, step326879⟩, True.intro⟩, step326880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151929 : Forces 13 101 11 [1,9,0,8,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232220⟩, True.intro⟩, True.intro⟩, step232221⟩, True.intro⟩, step232222⟩, True.intro⟩, step232223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89349 : Forces 13 101 10 [1,9,0,8,7,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151929
  decide +kernel

theorem step151930 : Forces 13 101 11 [1,0,9,8,7,0,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step326881 : Forces 13 101 13 [1,10,9,8,7,0,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step326882 : Forces 13 101 13 [1,10,9,8,7,12,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step393008 : Forces 13 101 14 [1,10,9,8,7,0,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step393009 : Forces 13 101 14 [1,10,9,8,7,13,4,12,6,0,3,2] [] Required := by
  refine collision 0 5 5 9 35 ?_
  decide +kernel

theorem step393010 : Forces 13 101 14 [1,10,9,8,7,0,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326883 : Forces 13 101 13 [1,10,9,8,7,0,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step393008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393009⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326884 : Forces 13 101 13 [1,10,9,8,7,0,4,0,6,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step232224 : Forces 13 101 12 [1,10,9,8,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326882⟩, True.intro⟩, step326883⟩, True.intro⟩, step326884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151931 : Forces 13 101 11 [1,10,9,8,7,0,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step232224
  decide +kernel

theorem step151932 : Forces 13 101 11 [1,0,9,8,7,10,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step151933 : Forces 13 101 11 [1,0,9,8,7,0,4,10,6,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151934 : Forces 13 101 11 [1,0,9,8,7,0,4,0,6,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step89350 : Forces 13 101 10 [1,0,9,8,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151932⟩, True.intro⟩, step151933⟩, True.intro⟩, step151934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89351 : Forces 13 101 10 [1,0,0,8,7,9,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89352 : Forces 13 101 10 [1,0,0,8,7,0,4,9,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step89353 : Forces 13 101 10 [1,0,0,8,7,0,4,0,6,9,3,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step43005 : Forces 13 101 9 [1,0,0,8,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89349⟩, step89350⟩, True.intro⟩, True.intro⟩, step89351⟩, True.intro⟩, step89352⟩, True.intro⟩, step89353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89354 : Forces 13 101 10 [1,0,0,0,7,8,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step232225 : Forces 13 101 12 [1,9,0,0,7,8,4,0,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step393011 : Forces 13 101 14 [1,9,11,0,7,8,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step393012 : Forces 13 101 14 [1,9,11,13,7,8,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step393013 : Forces 13 101 14 [1,9,11,0,7,8,4,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step393014 : Forces 13 101 14 [1,9,11,0,7,8,4,0,6,13,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step326885 : Forces 13 101 13 [1,9,11,0,7,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393013⟩, True.intro⟩, step393014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232226 : Forces 13 101 12 [1,9,11,0,7,8,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326885
  decide +kernel

theorem step393015 : Forces 13 101 14 [1,9,0,11,7,8,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step427525 : Forces 13 101 15 [1,9,13,11,7,8,4,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427526 : Forces 13 101 15 [1,9,13,11,7,8,4,14,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step427527 : Forces 13 101 15 [1,9,13,11,7,8,4,0,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step393016 : Forces 13 101 14 [1,9,13,11,7,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step427525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427526⟩, True.intro⟩, step427527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393017 : Forces 13 101 14 [1,9,0,11,7,8,4,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step393018 : Forces 13 101 14 [1,9,0,11,7,8,4,0,6,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step326886 : Forces 13 101 13 [1,9,0,11,7,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393017⟩, True.intro⟩, step393018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232227 : Forces 13 101 12 [1,9,0,11,7,8,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step326886
  decide +kernel

theorem step232228 : Forces 13 101 12 [1,9,0,0,7,8,4,11,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step232229 : Forces 13 101 12 [1,9,0,0,7,8,4,0,6,11,3,2] [] Required := by
  refine priced 8 [(2,p 0x890838b1c318818c2),(2,p 0x1121071618c6)] ?_
  decide +kernel

theorem step151935 : Forces 13 101 11 [1,9,0,0,7,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step232225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step232226⟩, step232227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step232228⟩, True.intro⟩, step232229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89355 : Forces 13 101 10 [1,9,0,0,7,8,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151935
  decide +kernel

theorem step151936 : Forces 13 101 11 [1,0,9,0,7,8,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151937 : Forces 13 101 11 [1,10,9,0,7,8,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step151938 : Forces 13 101 11 [1,0,9,10,7,8,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step151939 : Forces 13 101 11 [1,0,9,0,7,8,4,10,6,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151940 : Forces 13 101 11 [1,0,9,0,7,8,4,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89356 : Forces 13 101 10 [1,0,9,0,7,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151937⟩, True.intro⟩, step151938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151939⟩, True.intro⟩, step151940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89357 : Forces 13 101 10 [1,0,0,9,7,8,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89358 : Forces 13 101 10 [1,0,0,0,7,8,4,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step89359 : Forces 13 101 10 [1,0,0,0,7,8,4,0,6,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step43006 : Forces 13 101 9 [1,0,0,0,7,8,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89355⟩, step89356⟩, step89357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89358⟩, True.intro⟩, step89359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43007 : Forces 13 101 9 [1,0,0,0,7,0,4,8,6,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0x326292314818a39324c5227962882),(277,p 0x326292314818a39324c51e5962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step43008 : Forces 13 101 9 [1,0,0,0,7,0,4,0,6,8,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xa92838f1cc51a58e1882),(714,p 0x990838f18c51638e1882),(714,p 0x421018c61638a1082)] ?_
  decide +kernel

theorem step19289 : Forces 13 101 8 [1,0,0,0,7,0,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step43002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43003⟩, step43004⟩, step43005⟩, True.intro⟩, step43006⟩, True.intro⟩, step43007⟩, True.intro⟩, step43008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43009 : Forces 13 101 9 [1,0,0,0,0,7,4,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step151941 : Forces 13 101 11 [1,8,0,0,0,7,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step326887 : Forces 13 101 13 [1,8,10,0,0,7,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step393019 : Forces 13 101 14 [1,8,10,12,0,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step427528 : Forces 13 101 15 [1,8,10,12,13,7,4,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427529 : Forces 13 101 15 [1,8,10,12,13,7,4,14,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step427530 : Forces 13 101 15 [1,8,10,12,13,7,4,0,6,14,3,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step393020 : Forces 13 101 14 [1,8,10,12,13,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step427528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427529⟩, True.intro⟩, step427530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393021 : Forces 13 101 14 [1,8,10,12,0,7,4,13,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step393022 : Forces 13 101 14 [1,8,10,12,0,7,4,0,6,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step326888 : Forces 13 101 13 [1,8,10,12,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393020⟩, True.intro⟩, True.intro⟩, step393021⟩, True.intro⟩, step393022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326889 : Forces 13 101 13 [1,8,10,0,12,7,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step326890 : Forces 13 101 13 [1,8,10,0,0,7,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step326891 : Forces 13 101 13 [1,8,10,0,0,7,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step232230 : Forces 13 101 12 [1,8,10,0,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326888⟩, step326889⟩, True.intro⟩, True.intro⟩, step326890⟩, True.intro⟩, step326891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151942 : Forces 13 101 11 [1,8,10,0,0,7,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step232230
  decide +kernel

theorem step326892 : Forces 13 101 13 [1,8,0,10,0,7,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step393023 : Forces 13 101 14 [1,8,12,10,0,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step393024 : Forces 13 101 14 [1,8,12,10,13,7,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step393025 : Forces 13 101 14 [1,8,12,10,0,7,4,13,6,0,3,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step393026 : Forces 13 101 14 [1,8,12,10,0,7,4,0,6,13,3,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step326893 : Forces 13 101 13 [1,8,12,10,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393024⟩, True.intro⟩, True.intro⟩, step393025⟩, True.intro⟩, step393026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393027 : Forces 13 101 14 [1,8,0,10,12,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step393028 : Forces 13 101 14 [1,8,13,10,12,7,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step393029 : Forces 13 101 14 [1,8,0,10,12,7,4,13,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step393030 : Forces 13 101 14 [1,8,0,10,12,7,4,0,6,13,3,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step326894 : Forces 13 101 13 [1,8,0,10,12,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393029⟩, True.intro⟩, step393030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393031 : Forces 13 101 14 [1,8,0,10,0,7,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393032 : Forces 13 101 14 [1,8,13,10,0,7,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step393033 : Forces 13 101 14 [1,8,0,10,13,7,4,12,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step393034 : Forces 13 101 14 [1,8,0,10,0,7,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326895 : Forces 13 101 13 [1,8,0,10,0,7,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step393031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393032⟩, True.intro⟩, step393033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393035 : Forces 13 101 14 [1,8,0,10,0,7,4,0,6,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step393036 : Forces 13 101 14 [1,8,13,10,0,7,4,0,6,12,3,2] [] Required := by
  refine collision 2 4 8 12 23 ?_
  decide +kernel

theorem step393037 : Forces 13 101 14 [1,8,0,10,13,7,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 8 12 23 ?_
  decide +kernel

theorem step393038 : Forces 13 101 14 [1,8,0,10,0,7,4,13,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step326896 : Forces 13 101 13 [1,8,0,10,0,7,4,0,6,12,3,2] [] Required := by
  refine splitGap ?_ step393035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393036⟩, True.intro⟩, step393037⟩, True.intro⟩, True.intro⟩, step393038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232231 : Forces 13 101 12 [1,8,0,10,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326893⟩, True.intro⟩, step326894⟩, True.intro⟩, True.intro⟩, step326895⟩, True.intro⟩, step326896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151943 : Forces 13 101 11 [1,8,0,10,0,7,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step232231
  decide +kernel

theorem step326897 : Forces 13 101 13 [1,8,0,0,10,7,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step326898 : Forces 13 101 13 [1,8,12,0,10,7,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step393039 : Forces 13 101 14 [1,8,0,12,10,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step393040 : Forces 13 101 14 [1,8,13,12,10,7,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step393041 : Forces 13 101 14 [1,8,0,12,10,7,4,13,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step393042 : Forces 13 101 14 [1,8,0,12,10,7,4,0,6,13,3,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step326899 : Forces 13 101 13 [1,8,0,12,10,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393041⟩, True.intro⟩, step393042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393043 : Forces 13 101 14 [1,8,0,0,10,7,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step393044 : Forces 13 101 14 [1,8,13,0,10,7,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step393045 : Forces 13 101 14 [1,8,0,13,10,7,4,12,6,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step393046 : Forces 13 101 14 [1,8,0,0,10,7,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326900 : Forces 13 101 13 [1,8,0,0,10,7,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step393043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393044⟩, step393045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326901 : Forces 13 101 13 [1,8,0,0,10,7,4,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step232232 : Forces 13 101 12 [1,8,0,0,10,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326898⟩, step326899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326900⟩, True.intro⟩, step326901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151944 : Forces 13 101 11 [1,8,0,0,10,7,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step232232
  decide +kernel

theorem step151945 : Forces 13 101 11 [1,8,0,0,0,7,4,10,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262923cb24318818c2),(3333,p 0x59218c6),(1667,p 0x2108)] ?_
  decide +kernel

theorem step151946 : Forces 13 101 11 [1,8,0,0,0,7,4,0,6,10,3,2] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step89360 : Forces 13 101 10 [1,8,0,0,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151942⟩, step151943⟩, step151944⟩, True.intro⟩, True.intro⟩, step151945⟩, True.intro⟩, step151946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43010 : Forces 13 101 9 [1,8,0,0,0,7,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step89360
  decide +kernel

theorem step89361 : Forces 13 101 10 [1,0,8,0,0,7,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step326902 : Forces 13 101 13 [1,9,8,0,0,7,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step393047 : Forces 13 101 14 [1,9,8,12,0,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step393048 : Forces 13 101 14 [1,9,8,12,13,7,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step393049 : Forces 13 101 14 [1,9,8,12,0,7,4,13,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step393050 : Forces 13 101 14 [1,9,8,12,0,7,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step326903 : Forces 13 101 13 [1,9,8,12,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393048⟩, True.intro⟩, True.intro⟩, step393049⟩, True.intro⟩, step393050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393051 : Forces 13 101 14 [1,9,8,0,12,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step427531 : Forces 13 101 15 [1,9,8,13,12,7,4,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427532 : Forces 13 101 15 [1,9,8,13,12,7,4,14,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step427533 : Forces 13 101 15 [1,9,8,13,12,7,4,0,6,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step393052 : Forces 13 101 14 [1,9,8,13,12,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step427531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427532⟩, True.intro⟩, step427533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393053 : Forces 13 101 14 [1,9,8,0,12,7,4,13,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step393054 : Forces 13 101 14 [1,9,8,0,12,7,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step326904 : Forces 13 101 13 [1,9,8,0,12,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393053⟩, True.intro⟩, step393054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326905 : Forces 13 101 13 [1,9,8,0,0,7,4,12,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step326906 : Forces 13 101 13 [1,9,8,0,0,7,4,0,6,12,3,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step232233 : Forces 13 101 12 [1,9,8,0,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step326903⟩, step326904⟩, True.intro⟩, True.intro⟩, step326905⟩, True.intro⟩, step326906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151947 : Forces 13 101 11 [1,9,8,0,0,7,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step232233
  decide +kernel

theorem step89362 : Forces 13 101 10 [1,9,8,0,0,7,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151947
  decide +kernel

theorem step89363 : Forces 13 101 10 [1,0,8,9,0,7,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step151948 : Forces 13 101 11 [1,0,8,0,9,7,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151949 : Forces 13 101 11 [1,10,8,0,9,7,4,0,6,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151950 : Forces 13 101 11 [1,0,8,10,9,7,4,0,6,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e2106122082),(1,p 0x192949264a0e21060e1882)] ?_
  decide +kernel

theorem step151951 : Forces 13 101 11 [1,0,8,0,9,7,4,10,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step151952 : Forces 13 101 11 [1,0,8,0,9,7,4,0,6,10,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step89364 : Forces 13 101 10 [1,0,8,0,9,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151949⟩, True.intro⟩, step151950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151951⟩, True.intro⟩, step151952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89365 : Forces 13 101 10 [1,0,8,0,0,7,4,9,6,0,3,2] [] Required := by
  refine priced 10004 [(410,p 0x19314918a40c51c5a8c4d11c83162882),(574,p 0x3262923cb1083122082),(164,p 0x325a923cb10830e1882),(1311,p 0xb10840a1082)] ?_
  decide +kernel

theorem step89366 : Forces 13 101 10 [1,0,8,0,0,7,4,0,6,9,3,2] [] Required := by
  refine priced 10001 [(114,p 0x64c41c620c4cf1c83122082),(113,p 0x64941c4a0c44f1883122082),(909,p 0x4c941c420c3cd1083122082),(796,p 0x26420e3cb10830e1882)] ?_
  decide +kernel

theorem step43011 : Forces 13 101 9 [1,0,8,0,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89362⟩, True.intro⟩, step89363⟩, step89364⟩, True.intro⟩, True.intro⟩, step89365⟩, True.intro⟩, step89366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89367 : Forces 13 101 10 [1,0,0,8,0,7,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c4472905962882),(1,p 0x3262924c941c420c3c62904922082),(1,p 0x314a26420e34529038e1882)] ?_
  decide +kernel

theorem step326907 : Forces 13 101 13 [1,9,0,8,0,7,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step393055 : Forces 13 101 14 [1,9,12,8,0,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step393056 : Forces 13 101 14 [1,9,12,8,13,7,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step393057 : Forces 13 101 14 [1,9,12,8,0,7,4,13,6,0,3,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step393058 : Forces 13 101 14 [1,9,12,8,0,7,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step326908 : Forces 13 101 13 [1,9,12,8,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393056⟩, True.intro⟩, True.intro⟩, step393057⟩, True.intro⟩, step393058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393059 : Forces 13 101 14 [1,9,0,8,12,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step393060 : Forces 13 101 14 [1,9,13,8,12,7,4,0,6,0,3,2] [] Required := by
  refine collision 0 3 4 7 23 ?_
  decide +kernel

theorem step393061 : Forces 13 101 14 [1,9,0,8,12,7,4,13,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step393062 : Forces 13 101 14 [1,9,0,8,12,7,4,0,6,13,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step326909 : Forces 13 101 13 [1,9,0,8,12,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393061⟩, True.intro⟩, step393062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393063 : Forces 13 101 14 [1,9,0,8,0,7,4,12,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step393064 : Forces 13 101 14 [1,9,13,8,0,7,4,12,6,0,3,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step393065 : Forces 13 101 14 [1,9,0,8,13,7,4,12,6,0,3,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step393066 : Forces 13 101 14 [1,9,0,8,0,7,4,12,6,13,3,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step326910 : Forces 13 101 13 [1,9,0,8,0,7,4,12,6,0,3,2] [] Required := by
  refine splitGap ?_ step393063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393064⟩, True.intro⟩, step393065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393067 : Forces 13 101 14 [1,9,0,8,0,7,4,0,6,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step393068 : Forces 13 101 14 [1,9,13,8,0,7,4,0,6,12,3,2] [] Required := by
  refine collision 0 3 8 12 23 ?_
  decide +kernel

theorem step393069 : Forces 13 101 14 [1,9,0,8,13,7,4,0,6,12,3,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step393070 : Forces 13 101 14 [1,9,0,8,0,7,4,13,6,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step326911 : Forces 13 101 13 [1,9,0,8,0,7,4,0,6,12,3,2] [] Required := by
  refine splitGap ?_ step393067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393068⟩, True.intro⟩, step393069⟩, True.intro⟩, True.intro⟩, step393070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step232234 : Forces 13 101 12 [1,9,0,8,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326908⟩, True.intro⟩, step326909⟩, True.intro⟩, True.intro⟩, step326910⟩, True.intro⟩, step326911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151953 : Forces 13 101 11 [1,9,0,8,0,7,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step232234
  decide +kernel

theorem step89368 : Forces 13 101 10 [1,9,0,8,0,7,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151953
  decide +kernel

theorem step89369 : Forces 13 101 10 [1,0,9,8,0,7,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step89370 : Forces 13 101 10 [1,0,0,8,9,7,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89371 : Forces 13 101 10 [1,0,0,8,0,7,4,9,6,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c628c4c929079a3082),(454,p 0x64c52452903c62904922082),(1364,p 0x38a1082)] ?_
  decide +kernel

theorem step89372 : Forces 13 101 10 [1,0,0,8,0,7,4,0,6,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3c62904922082),(1,p 0x4c941c420c3c629048e1882)] ?_
  decide +kernel

theorem step43012 : Forces 13 101 9 [1,0,0,8,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89368⟩, step89369⟩, True.intro⟩, step89370⟩, True.intro⟩, True.intro⟩, step89371⟩, True.intro⟩, step89372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89373 : Forces 13 101 10 [1,0,0,0,8,7,4,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step326912 : Forces 13 101 13 [1,9,0,0,8,7,4,0,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step393071 : Forces 13 101 14 [1,9,12,0,8,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step393072 : Forces 13 101 14 [1,9,12,13,8,7,4,0,6,0,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step393073 : Forces 13 101 14 [1,9,12,0,8,7,4,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step393074 : Forces 13 101 14 [1,9,12,0,8,7,4,0,6,13,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step326913 : Forces 13 101 13 [1,9,12,0,8,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step393072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393073⟩, True.intro⟩, step393074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393075 : Forces 13 101 14 [1,9,0,12,8,7,4,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step427534 : Forces 13 101 15 [1,9,13,12,8,7,4,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step427535 : Forces 13 101 15 [1,9,13,12,8,7,4,14,6,0,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step427536 : Forces 13 101 15 [1,9,13,12,8,7,4,0,6,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step393076 : Forces 13 101 14 [1,9,13,12,8,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step427534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427535⟩, True.intro⟩, step427536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step393077 : Forces 13 101 14 [1,9,0,12,8,7,4,13,6,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step393078 : Forces 13 101 14 [1,9,0,12,8,7,4,0,6,13,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step326914 : Forces 13 101 13 [1,9,0,12,8,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step393075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step393076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step393077⟩, True.intro⟩, step393078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step326915 : Forces 13 101 13 [1,9,0,0,8,7,4,12,6,0,3,2] [] Required := by
  refine priced 40 [(2,p 0xc98a48c520628e314614a2933c718838c2),(1,p 0x19314916a40d24318818c2),(6,p 0x18c6)] ?_
  decide +kernel

theorem step326916 : Forces 13 101 13 [1,9,0,0,8,7,4,0,6,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step232235 : Forces 13 101 12 [1,9,0,0,8,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step326912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step326913⟩, step326914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step326915⟩, True.intro⟩, step326916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151954 : Forces 13 101 11 [1,9,0,0,8,7,4,0,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step232235
  decide +kernel

theorem step89374 : Forces 13 101 10 [1,9,0,0,8,7,4,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151954
  decide +kernel

theorem step151955 : Forces 13 101 11 [1,0,9,0,8,7,4,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step151956 : Forces 13 101 11 [1,10,9,0,8,7,4,0,6,0,3,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step151957 : Forces 13 101 11 [1,0,9,10,8,7,4,0,6,0,3,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step151958 : Forces 13 101 11 [1,0,9,0,8,7,4,10,6,0,3,2] [] Required := by
  refine priced 10000 [(357,p 0x326292314818a3911c83162882),(357,p 0xc94a48b10830e1882),(1429,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step151959 : Forces 13 101 11 [1,0,9,0,8,7,4,0,6,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step89375 : Forces 13 101 10 [1,0,9,0,8,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step151955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151956⟩, True.intro⟩, step151957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151958⟩, True.intro⟩, step151959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89376 : Forces 13 101 10 [1,0,0,9,8,7,4,0,6,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0xc98a49325071283084145922082),(834,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step89377 : Forces 13 101 10 [1,0,0,0,8,7,4,9,6,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step89378 : Forces 13 101 10 [1,0,0,0,8,7,4,0,6,9,3,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step43013 : Forces 13 101 9 [1,0,0,0,8,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step89373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step89374⟩, step89375⟩, step89376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89377⟩, True.intro⟩, step89378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43014 : Forces 13 101 9 [1,0,0,0,0,7,4,8,6,0,3,2] [] Required := by
  refine priced 10003 [(143,p 0x326292314818a38c5189a679a3082),(1000,p 0xc98a48a52089a4922082),(143,p 0x64c52479a4922082),(857,p 0x59238a1082)] ?_
  decide +kernel

theorem step43015 : Forces 13 101 9 [1,0,0,0,0,7,4,0,6,8,3,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step19290 : Forces 13 101 8 [1,0,0,0,0,7,4,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step43009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step43010⟩, step43011⟩, step43012⟩, step43013⟩, True.intro⟩, True.intro⟩, step43014⟩, True.intro⟩, step43015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19291 : Forces 13 101 8 [1,0,0,0,0,0,4,7,6,0,3,2] [] Required := by
  refine priced 9998 [(263,p 0x64c52462903147269a26962882),(263,p 0x64c524629031472699e5962882),(263,p 0x64c524629031472689e5922082),(527,p 0x294a1e59248e1882),(395,p 0x1e59238a1082),(657,p 0x59238a1082)] ?_
  decide +kernel

theorem step19292 : Forces 13 101 8 [1,0,0,0,0,0,4,0,6,7,3,2] [] Required := by
  refine priced 10002 [(455,p 0x1525072279e5922082),(454,p 0x1525072279a58e1882),(455,p 0x1325071e69648e1882),(909,p 0x1321071e69638e1882)] ?_
  decide +kernel

end Pure13L101
