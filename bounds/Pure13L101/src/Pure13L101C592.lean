import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63440 : Forces 13 101 10 [1,7,0,0,3,0,5,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step117184 : Forces 13 101 11 [1,7,9,0,3,0,5,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117185 : Forces 13 101 11 [1,7,9,10,3,0,5,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117186 : Forces 13 101 11 [1,7,9,0,3,10,5,0,0,0,2,4] [] Required := by
  refine priced 10004 [(417,p 0x19653250710830841478e41852082902),(2500,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step186889 : Forces 13 101 12 [1,7,9,0,3,0,5,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186890 : Forces 13 101 12 [1,7,9,11,3,0,5,10,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step186891 : Forces 13 101 12 [1,7,9,0,3,11,5,10,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step275223 : Forces 13 101 13 [1,7,9,0,3,0,5,10,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275224 : Forces 13 101 13 [1,7,9,12,3,0,5,10,11,0,2,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step275225 : Forces 13 101 13 [1,7,9,0,3,12,5,10,11,0,2,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step361089 : Forces 13 101 14 [1,7,9,0,3,0,5,10,11,12,2,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step361090 : Forces 13 101 14 [1,7,9,13,3,0,5,10,11,12,2,4] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step361091 : Forces 13 101 14 [1,7,9,0,3,13,5,10,11,12,2,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step275226 : Forces 13 101 13 [1,7,9,0,3,0,5,10,11,12,2,4] [] Required := by
  refine splitGap ?_ step361089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361090⟩, True.intro⟩, step361091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186892 : Forces 13 101 12 [1,7,9,0,3,0,5,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step275223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275224⟩, True.intro⟩, step275225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186893 : Forces 13 101 12 [1,7,9,0,3,0,5,10,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117187 : Forces 13 101 11 [1,7,9,0,3,0,5,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step186889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186890⟩, True.intro⟩, step186891⟩, True.intro⟩, True.intro⟩, step186892⟩, step186893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186894 : Forces 13 101 12 [1,7,9,0,3,0,5,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186895 : Forces 13 101 12 [1,7,9,11,3,0,5,0,10,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step186896 : Forces 13 101 12 [1,7,9,0,3,11,5,0,10,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step186897 : Forces 13 101 12 [1,7,9,0,3,0,5,11,10,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step186898 : Forces 13 101 12 [1,7,9,0,3,0,5,0,10,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117188 : Forces 13 101 11 [1,7,9,0,3,0,5,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step186894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186895⟩, True.intro⟩, step186896⟩, True.intro⟩, step186897⟩, True.intro⟩, step186898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117189 : Forces 13 101 11 [1,7,9,0,3,0,5,0,0,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63441 : Forces 13 101 10 [1,7,9,0,3,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117185⟩, True.intro⟩, step117186⟩, True.intro⟩, step117187⟩, step117188⟩, step117189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117190 : Forces 13 101 11 [1,7,0,9,3,0,5,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step117191 : Forces 13 101 11 [1,7,10,9,3,0,5,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117192 : Forces 13 101 11 [1,7,0,9,3,10,5,0,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xcb2b928389418420a34518828c2),(1,p 0xba64210)] ?_
  decide +kernel

theorem step117193 : Forces 13 101 11 [1,7,0,9,3,0,5,10,0,0,2,4] [] Required := by
  refine priced 10003 [(351,p 0x1964c4a05a4e4c8314418834518828c2),(702,p 0x1964b4a04a4e44831439882c518828c2),(175,p 0x324a523c631418c6)] ?_
  decide +kernel

theorem step186899 : Forces 13 101 12 [1,7,0,9,3,0,5,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186900 : Forces 13 101 12 [1,7,11,9,3,0,5,0,10,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step186901 : Forces 13 101 12 [1,7,0,9,3,11,5,0,10,0,2,4] [] Required := by
  refine priced 9996 [(217,p 0xc98a499310712830941442083c618830c2),(435,p 0x64c524b928388418420a2c518828c2),(652,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step186902 : Forces 13 101 12 [1,7,0,9,3,0,5,11,10,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831441882c518828c2),(371,p 0x64c5245a904c831439882c518828c2),(370,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step409959 : Forces 13 101 15 [1,7,0,9,3,0,5,0,10,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step409960 : Forces 13 101 15 [1,7,14,9,3,0,5,0,10,11,2,4] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step409961 : Forces 13 101 15 [1,7,0,9,3,14,5,0,10,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step409962 : Forces 13 101 15 [1,7,0,9,3,0,5,14,10,11,2,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step361092 : Forces 13 101 14 [1,7,0,9,3,0,5,0,10,11,2,4] [] Required := by
  refine splitGap ?_ step409959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409960⟩, True.intro⟩, True.intro⟩, step409961⟩, True.intro⟩, step409962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275227 : Forces 13 101 13 [1,7,0,9,3,0,5,0,10,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361092
  decide +kernel

theorem step186903 : Forces 13 101 12 [1,7,0,9,3,0,5,0,10,11,2,4] [] Required := by
  refine advance 3 5 ?_ step275227
  decide +kernel

theorem step117194 : Forces 13 101 11 [1,7,0,9,3,0,5,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step186899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186900⟩, True.intro⟩, True.intro⟩, step186901⟩, True.intro⟩, step186902⟩, True.intro⟩, step186903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117195 : Forces 13 101 11 [1,7,0,9,3,0,5,0,0,10,2,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step63442 : Forces 13 101 10 [1,7,0,9,3,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117191⟩, True.intro⟩, True.intro⟩, step117192⟩, True.intro⟩, step117193⟩, step117194⟩, step117195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117196 : Forces 13 101 11 [1,7,0,0,3,9,5,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step117197 : Forces 13 101 11 [1,7,10,0,3,9,5,0,0,0,2,4] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step117198 : Forces 13 101 11 [1,7,0,10,3,9,5,0,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0xcb2b928389418420a34518828c2),(1,p 0xba64210)] ?_
  decide +kernel

theorem step117199 : Forces 13 101 11 [1,7,0,0,3,9,5,10,0,0,2,4] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step186904 : Forces 13 101 12 [1,7,0,0,3,9,5,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step186905 : Forces 13 101 12 [1,7,11,0,3,9,5,0,10,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step186906 : Forces 13 101 12 [1,7,0,11,3,9,5,0,10,0,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step186907 : Forces 13 101 12 [1,7,0,0,3,9,5,11,10,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0xc98a48c520628e314616a29344818838c2),(1153,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step186908 : Forces 13 101 12 [1,7,0,0,3,9,5,0,10,11,2,4] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step117200 : Forces 13 101 11 [1,7,0,0,3,9,5,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step186904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186905⟩, step186906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186907⟩, True.intro⟩, step186908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117201 : Forces 13 101 11 [1,7,0,0,3,9,5,0,0,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63443 : Forces 13 101 10 [1,7,0,0,3,9,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117197⟩, step117198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117199⟩, step117200⟩, step117201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117202 : Forces 13 101 11 [1,7,0,0,3,0,5,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step186909 : Forces 13 101 12 [1,7,10,0,3,0,5,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186910 : Forces 13 101 12 [1,7,10,11,3,0,5,9,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step186911 : Forces 13 101 12 [1,7,10,0,3,11,5,9,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step275228 : Forces 13 101 13 [1,7,10,0,3,0,5,9,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275229 : Forces 13 101 13 [1,7,10,12,3,0,5,9,11,0,2,4] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step275230 : Forces 13 101 13 [1,7,10,0,3,12,5,9,11,0,2,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step275231 : Forces 13 101 13 [1,7,10,0,3,0,5,9,11,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step186912 : Forces 13 101 12 [1,7,10,0,3,0,5,9,11,0,2,4] [] Required := by
  refine splitGap ?_ step275228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275229⟩, True.intro⟩, step275230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186913 : Forces 13 101 12 [1,7,10,0,3,0,5,9,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117203 : Forces 13 101 11 [1,7,10,0,3,0,5,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step186909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186910⟩, True.intro⟩, step186911⟩, True.intro⟩, True.intro⟩, step186912⟩, step186913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186914 : Forces 13 101 12 [1,7,0,10,3,0,5,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step186915 : Forces 13 101 12 [1,7,11,10,3,0,5,9,0,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step186916 : Forces 13 101 12 [1,7,0,10,3,11,5,9,0,0,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step186917 : Forces 13 101 12 [1,7,0,10,3,0,5,9,11,0,2,4] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831441882c518828c2),(371,p 0x64c5245a904c831439882c518828c2),(370,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step186918 : Forces 13 101 12 [1,7,0,10,3,0,5,9,0,11,2,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step117204 : Forces 13 101 11 [1,7,0,10,3,0,5,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step186914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186915⟩, True.intro⟩, True.intro⟩, step186916⟩, True.intro⟩, True.intro⟩, step186917⟩, step186918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117205 : Forces 13 101 11 [1,7,0,0,3,10,5,9,0,0,2,4] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117206 : Forces 13 101 11 [1,7,0,0,3,0,5,9,10,0,2,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step186919 : Forces 13 101 12 [1,7,0,0,3,0,5,9,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step361093 : Forces 13 101 14 [1,7,11,0,3,0,5,9,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step361094 : Forces 13 101 14 [1,7,11,13,3,0,5,9,0,10,2,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step361095 : Forces 13 101 14 [1,7,11,0,3,13,5,9,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step361096 : Forces 13 101 14 [1,7,11,0,3,0,5,9,13,10,2,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(834,p 0x3c63142908)] ?_
  decide +kernel

theorem step275232 : Forces 13 101 13 [1,7,11,0,3,0,5,9,0,10,2,4] [] Required := by
  refine splitGap ?_ step361093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361094⟩, True.intro⟩, step361095⟩, True.intro⟩, True.intro⟩, step361096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186920 : Forces 13 101 12 [1,7,11,0,3,0,5,9,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275232
  decide +kernel

theorem step186921 : Forces 13 101 12 [1,7,0,11,3,0,5,9,0,10,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step186922 : Forces 13 101 12 [1,7,0,0,3,11,5,9,0,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step186923 : Forces 13 101 12 [1,7,0,0,3,0,5,9,11,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step117207 : Forces 13 101 11 [1,7,0,0,3,0,5,9,0,10,2,4] [] Required := by
  refine splitGap ?_ step186919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186920⟩, step186921⟩, True.intro⟩, step186922⟩, True.intro⟩, True.intro⟩, step186923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63444 : Forces 13 101 10 [1,7,0,0,3,0,5,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step117202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117203⟩, step117204⟩, True.intro⟩, step117205⟩, True.intro⟩, True.intro⟩, step117206⟩, step117207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117208 : Forces 13 101 11 [1,7,0,0,3,0,5,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step186924 : Forces 13 101 12 [1,7,10,0,3,0,5,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186925 : Forces 13 101 12 [1,7,10,11,3,0,5,0,9,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step275233 : Forces 13 101 13 [1,7,10,0,3,11,5,0,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275234 : Forces 13 101 13 [1,7,10,12,3,11,5,0,9,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step275235 : Forces 13 101 13 [1,7,10,0,3,11,5,12,9,0,2,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step275236 : Forces 13 101 13 [1,7,10,0,3,11,5,0,9,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step186926 : Forces 13 101 12 [1,7,10,0,3,11,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step275233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275235⟩, True.intro⟩, step275236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275237 : Forces 13 101 13 [1,7,10,0,3,0,5,11,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275238 : Forces 13 101 13 [1,7,10,12,3,0,5,11,9,0,2,4] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step275239 : Forces 13 101 13 [1,7,10,0,3,12,5,11,9,0,2,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step275240 : Forces 13 101 13 [1,7,10,0,3,0,5,11,9,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step186927 : Forces 13 101 12 [1,7,10,0,3,0,5,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step275237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275238⟩, True.intro⟩, step275239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186928 : Forces 13 101 12 [1,7,10,0,3,0,5,0,9,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117209 : Forces 13 101 11 [1,7,10,0,3,0,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step186924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186925⟩, True.intro⟩, step186926⟩, True.intro⟩, step186927⟩, True.intro⟩, step186928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186929 : Forces 13 101 12 [1,7,0,10,3,0,5,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step186930 : Forces 13 101 12 [1,7,11,10,3,0,5,0,9,0,2,4] [] Required := by
  refine priced 25 [(1,p 0x32629264b41c99262873103186),(2,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step186931 : Forces 13 101 12 [1,7,0,10,3,11,5,0,9,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0xc98a499310712830941442083c618830c2),(196,p 0x64c5249928388418420a2c518828c2),(883,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step186932 : Forces 13 101 12 [1,7,0,10,3,0,5,11,9,0,2,4] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520628e4c931441883c518828c2),(257,p 0xc98a48c5205a8e4c8314398834518828c2),(513,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step186933 : Forces 13 101 12 [1,7,0,10,3,0,5,0,9,11,2,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step117210 : Forces 13 101 11 [1,7,0,10,3,0,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step186929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186930⟩, True.intro⟩, True.intro⟩, step186931⟩, True.intro⟩, step186932⟩, True.intro⟩, step186933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186934 : Forces 13 101 12 [1,7,0,0,3,10,5,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step186935 : Forces 13 101 12 [1,7,11,0,3,10,5,0,9,0,2,4] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step186936 : Forces 13 101 12 [1,7,0,11,3,10,5,0,9,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0xc98a499310712830941442083c618830c2),(196,p 0x64c5249928388418420a2c518828c2),(883,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step275241 : Forces 13 101 13 [1,7,0,0,3,10,5,11,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step275242 : Forces 13 101 13 [1,7,12,0,3,10,5,11,9,0,2,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step275243 : Forces 13 101 13 [1,7,0,12,3,10,5,11,9,0,2,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step275244 : Forces 13 101 13 [1,7,0,0,3,10,5,11,9,12,2,4] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step186937 : Forces 13 101 12 [1,7,0,0,3,10,5,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step275241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275242⟩, step275243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186938 : Forces 13 101 12 [1,7,0,0,3,10,5,0,9,11,2,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step117211 : Forces 13 101 11 [1,7,0,0,3,10,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step186934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186935⟩, step186936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186937⟩, True.intro⟩, step186938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117212 : Forces 13 101 11 [1,7,0,0,3,0,5,10,9,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step117213 : Forces 13 101 11 [1,7,0,0,3,0,5,0,9,10,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63445 : Forces 13 101 10 [1,7,0,0,3,0,5,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step117208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117209⟩, step117210⟩, True.intro⟩, step117211⟩, True.intro⟩, step117212⟩, True.intro⟩, step117213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117214 : Forces 13 101 11 [1,7,0,0,3,0,5,0,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step275245 : Forces 13 101 13 [1,7,10,0,3,0,5,0,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step275246 : Forces 13 101 13 [1,7,10,12,3,0,5,0,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step275247 : Forces 13 101 13 [1,7,10,0,3,12,5,0,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step275248 : Forces 13 101 13 [1,7,10,0,3,0,5,12,0,9,2,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step275249 : Forces 13 101 13 [1,7,10,0,3,0,5,0,12,9,2,4] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step186939 : Forces 13 101 12 [1,7,10,0,3,0,5,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step275245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275246⟩, True.intro⟩, step275247⟩, True.intro⟩, step275248⟩, step275249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117215 : Forces 13 101 11 [1,7,10,0,3,0,5,0,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step186939
  decide +kernel

theorem step275250 : Forces 13 101 13 [1,7,0,10,3,0,5,0,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step275251 : Forces 13 101 13 [1,7,12,10,3,0,5,0,0,9,2,4] [] Required := by
  refine priced 20 [(2,p 0xcae520e4483143988),(1,p 0x55121071e398a)] ?_
  decide +kernel

theorem step275252 : Forces 13 101 13 [1,7,0,10,3,12,5,0,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step275253 : Forces 13 101 13 [1,7,0,10,3,0,5,12,0,9,2,4] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step409963 : Forces 13 101 15 [1,7,0,10,3,0,5,0,12,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step409964 : Forces 13 101 15 [1,7,14,10,3,0,5,0,12,9,2,4] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step409965 : Forces 13 101 15 [1,7,0,10,3,14,5,0,12,9,2,4] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step409966 : Forces 13 101 15 [1,7,0,10,3,0,5,14,12,9,2,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step361097 : Forces 13 101 14 [1,7,0,10,3,0,5,0,12,9,2,4] [] Required := by
  refine splitGap ?_ step409963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409964⟩, True.intro⟩, True.intro⟩, step409965⟩, True.intro⟩, step409966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275254 : Forces 13 101 13 [1,7,0,10,3,0,5,0,12,9,2,4] [] Required := by
  refine advance 3 5 ?_ step361097
  decide +kernel

theorem step186940 : Forces 13 101 12 [1,7,0,10,3,0,5,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step275250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275251⟩, True.intro⟩, True.intro⟩, step275252⟩, True.intro⟩, step275253⟩, step275254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117216 : Forces 13 101 11 [1,7,0,10,3,0,5,0,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step186940
  decide +kernel

theorem step117217 : Forces 13 101 11 [1,7,0,0,3,10,5,0,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step117218 : Forces 13 101 11 [1,7,0,0,3,0,5,10,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step117219 : Forces 13 101 11 [1,7,0,0,3,0,5,0,10,9,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63446 : Forces 13 101 10 [1,7,0,0,3,0,5,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step117214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117215⟩, step117216⟩, True.intro⟩, step117217⟩, True.intro⟩, step117218⟩, step117219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29805 : Forces 13 101 9 [1,7,0,0,3,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63441⟩, step63442⟩, True.intro⟩, step63443⟩, True.intro⟩, step63444⟩, step63445⟩, step63446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13714 : Forces 13 101 8 [1,7,0,0,3,0,5,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29805
  decide +kernel

theorem step29806 : Forces 13 101 9 [1,0,7,0,3,0,5,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step117220 : Forces 13 101 11 [1,8,7,0,3,0,5,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117221 : Forces 13 101 11 [1,8,7,10,3,0,5,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117222 : Forces 13 101 11 [1,8,7,0,3,10,5,0,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step117223 : Forces 13 101 11 [1,8,7,0,3,0,5,10,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step186941 : Forces 13 101 12 [1,8,7,0,3,0,5,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186942 : Forces 13 101 12 [1,8,7,11,3,0,5,0,10,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step186943 : Forces 13 101 12 [1,8,7,0,3,11,5,0,10,0,2,4] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step186944 : Forces 13 101 12 [1,8,7,0,3,0,5,11,10,0,2,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step186945 : Forces 13 101 12 [1,8,7,0,3,0,5,0,10,11,2,4] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step117224 : Forces 13 101 11 [1,8,7,0,3,0,5,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step186941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186942⟩, True.intro⟩, step186943⟩, True.intro⟩, step186944⟩, True.intro⟩, step186945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117225 : Forces 13 101 11 [1,8,7,0,3,0,5,0,0,10,2,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step63447 : Forces 13 101 10 [1,8,7,0,3,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117221⟩, True.intro⟩, step117222⟩, True.intro⟩, step117223⟩, step117224⟩, step117225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29807 : Forces 13 101 9 [1,8,7,0,3,0,5,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63447
  decide +kernel

theorem step29808 : Forces 13 101 9 [1,0,7,8,3,0,5,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step29809 : Forces 13 101 9 [1,0,7,0,3,8,5,0,0,0,2,4] [] Required := by
  refine priced 10005 [(455,p 0x32cb2520e250612828f1c831a3082),(454,p 0x32ca64a0e210610828d14830e1882),(455,p 0xcaa990838b10830e1882),(454,p 0x5d321080e1882)] ?_
  decide +kernel

theorem step63448 : Forces 13 101 10 [1,0,7,0,3,0,5,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step186946 : Forces 13 101 12 [1,9,7,0,3,0,5,8,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step186947 : Forces 13 101 12 [1,9,7,11,3,0,5,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step186948 : Forces 13 101 12 [1,9,7,0,3,11,5,8,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step186949 : Forces 13 101 12 [1,9,7,0,3,0,5,8,11,0,2,4] [] Required := by
  refine priced 9996 [(104,p 0xc98a48c520628e4c931499041872083902),(729,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step186950 : Forces 13 101 12 [1,9,7,0,3,0,5,8,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117226 : Forces 13 101 11 [1,9,7,0,3,0,5,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step186946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186947⟩, True.intro⟩, step186948⟩, True.intro⟩, True.intro⟩, step186949⟩, step186950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63449 : Forces 13 101 10 [1,9,7,0,3,0,5,8,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117226
  decide +kernel

theorem step63450 : Forces 13 101 10 [1,0,7,9,3,0,5,8,0,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0xcb26250252726418a1cc4162882),(834,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63451 : Forces 13 101 10 [1,0,7,0,3,9,5,8,0,0,2,4] [] Required := by
  refine priced 10005 [(139,p 0x1964c4a0624e2d261492911c831e3882),(278,p 0x1964c4a0524e252612928f1c831a3082),(324,p 0x32c92940d14830e1882),(1065,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step63452 : Forces 13 101 10 [1,0,7,0,3,0,5,8,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step117227 : Forces 13 101 11 [1,0,7,0,3,0,5,8,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step117228 : Forces 13 101 11 [1,10,7,0,3,0,5,8,0,9,2,4] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step117229 : Forces 13 101 11 [1,0,7,10,3,0,5,8,0,9,2,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step117230 : Forces 13 101 11 [1,0,7,0,3,10,5,8,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step117231 : Forces 13 101 11 [1,0,7,0,3,0,5,8,10,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step63453 : Forces 13 101 10 [1,0,7,0,3,0,5,8,0,9,2,4] [] Required := by
  refine splitGap ?_ step117227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step117228⟩, True.intro⟩, step117229⟩, True.intro⟩, step117230⟩, True.intro⟩, True.intro⟩, step117231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29810 : Forces 13 101 9 [1,0,7,0,3,0,5,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63449⟩, True.intro⟩, step63450⟩, True.intro⟩, step63451⟩, True.intro⟩, True.intro⟩, step63452⟩, step63453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63454 : Forces 13 101 10 [1,0,7,0,3,0,5,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step186951 : Forces 13 101 12 [1,9,7,0,3,0,5,0,8,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step186952 : Forces 13 101 12 [1,9,7,11,3,0,5,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step186953 : Forces 13 101 12 [1,9,7,0,3,11,5,0,8,0,2,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step186954 : Forces 13 101 12 [1,9,7,0,3,0,5,11,8,0,2,4] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step186955 : Forces 13 101 12 [1,9,7,0,3,0,5,0,8,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117232 : Forces 13 101 11 [1,9,7,0,3,0,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step186951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186952⟩, True.intro⟩, step186953⟩, True.intro⟩, step186954⟩, True.intro⟩, step186955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63455 : Forces 13 101 10 [1,9,7,0,3,0,5,0,8,0,2,4] [] Required := by
  refine advance 0 2 ?_ step117232
  decide +kernel

theorem step63456 : Forces 13 101 10 [1,0,7,9,3,0,5,0,8,0,2,4] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step63457 : Forces 13 101 10 [1,0,7,0,3,9,5,0,8,0,2,4] [] Required := by
  refine priced 10001 [(357,p 0x193149325a0e250612828f1c831a3082),(714,p 0x193149264a0e210610828d14830e1882),(358,p 0x64b524990838b14830e1882),(1071,p 0xa1082)] ?_
  decide +kernel

theorem step63458 : Forces 13 101 10 [1,0,7,0,3,0,5,9,8,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63459 : Forces 13 101 10 [1,0,7,0,3,0,5,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step29811 : Forces 13 101 9 [1,0,7,0,3,0,5,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63455⟩, True.intro⟩, step63456⟩, True.intro⟩, step63457⟩, True.intro⟩, step63458⟩, True.intro⟩, step63459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29812 : Forces 13 101 9 [1,0,7,0,3,0,5,0,0,8,2,4] [] Required := by
  refine priced 9998 [(339,p 0x1964c41c990628f1883162882),(169,p 0x1964b41c890628f1883162882),(763,p 0x174c841c78e628b14830e1882),(678,p 0x4d121071e318a14840e1882),(85,p 0x21080a1082)] ?_
  decide +kernel

theorem step13715 : Forces 13 101 8 [1,0,7,0,3,0,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29807⟩, True.intro⟩, step29808⟩, True.intro⟩, step29809⟩, True.intro⟩, step29810⟩, step29811⟩, step29812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13716 : Forces 13 101 8 [1,0,0,7,3,0,5,0,0,0,2,4] [] Required := by
  refine priced 9999 [(327,p 0x65964c41c99262883107962882),(708,p 0x65954941c89062873105962882),(28,p 0x329a2420e3c631438a1082),(81,p 0x5d321080a1082),(355,p 0x1725290a1082),(81,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step13717 : Forces 13 101 8 [1,0,0,0,3,7,5,0,0,0,2,4] [] Required := by
  refine priced 9999 [(222,p 0x6594c941c420c21051e6922082),(1111,p 0x6594c941c420c21051e58e1882),(667,p 0x194d321071638e1882),(667,p 0x94a438a1082)] ?_
  decide +kernel

end Pure13L101
