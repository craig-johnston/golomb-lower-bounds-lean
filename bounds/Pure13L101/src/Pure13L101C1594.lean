import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42398 : Forces 13 101 9 [1,0,0,7,4,0,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step149843 : Forces 13 101 11 [1,8,0,7,4,0,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step149844 : Forces 13 101 11 [1,8,10,7,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step322189 : Forces 13 101 13 [1,8,0,7,4,10,6,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step322190 : Forces 13 101 13 [1,8,12,7,4,10,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step322191 : Forces 13 101 13 [1,8,0,7,4,10,6,12,0,0,3,2] [] Required := by
  refine priced 5002 [(345,p 0x65931281493894984a4a3c618830c2),(517,p 0x6494a418c6)] ?_
  decide +kernel

theorem step389829 : Forces 13 101 14 [1,8,0,7,4,10,6,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389830 : Forces 13 101 14 [1,8,13,7,4,10,6,0,12,0,3,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step442051 : Forces 13 101 16 [1,8,0,7,4,10,6,13,12,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442052 : Forces 13 101 16 [1,8,15,7,4,10,6,13,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step442053 : Forces 13 101 16 [1,8,0,7,4,10,6,13,12,15,3,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step425806 : Forces 13 101 15 [1,8,0,7,4,10,6,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step442051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389831 : Forces 13 101 14 [1,8,0,7,4,10,6,13,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step425806
  decide +kernel

theorem step389832 : Forces 13 101 14 [1,8,0,7,4,10,6,0,12,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step322192 : Forces 13 101 13 [1,8,0,7,4,10,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step389829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389831⟩, True.intro⟩, step389832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322193 : Forces 13 101 13 [1,8,0,7,4,10,6,0,0,12,3,2] [] Required := by
  refine priced 8 [(1,p 0x194c841c420c2c418820c2),(1,p 0x1344841c18c6),(2,p 0x264210)] ?_
  decide +kernel

theorem step228638 : Forces 13 101 12 [1,8,0,7,4,10,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step322189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322190⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322191⟩, step322192⟩, step322193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149845 : Forces 13 101 11 [1,8,0,7,4,10,6,0,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step228638
  decide +kernel

theorem step322194 : Forces 13 101 13 [1,8,0,7,4,0,6,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step322195 : Forces 13 101 13 [1,8,12,7,4,0,6,10,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4473143988)] ?_
  decide +kernel

theorem step322196 : Forces 13 101 13 [1,8,0,7,4,12,6,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step389833 : Forces 13 101 14 [1,8,0,7,4,0,6,10,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389834 : Forces 13 101 14 [1,8,13,7,4,0,6,10,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425807 : Forces 13 101 15 [1,8,0,7,4,13,6,10,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425808 : Forces 13 101 15 [1,8,14,7,4,13,6,10,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step425809 : Forces 13 101 15 [1,8,0,7,4,13,6,10,12,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389835 : Forces 13 101 14 [1,8,0,7,4,13,6,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step425807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389836 : Forces 13 101 14 [1,8,0,7,4,0,6,10,12,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step322197 : Forces 13 101 13 [1,8,0,7,4,0,6,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step389833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389834⟩, True.intro⟩, True.intro⟩, step389835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389837 : Forces 13 101 14 [1,8,0,7,4,0,6,10,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step425810 : Forces 13 101 15 [1,8,13,7,4,0,6,10,0,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step425811 : Forces 13 101 15 [1,8,13,7,4,14,6,10,0,12,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step425812 : Forces 13 101 15 [1,8,13,7,4,0,6,10,14,12,3,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step389838 : Forces 13 101 14 [1,8,13,7,4,0,6,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step425810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425811⟩, True.intro⟩, True.intro⟩, step425812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389839 : Forces 13 101 14 [1,8,0,7,4,13,6,10,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425813 : Forces 13 101 15 [1,8,0,7,4,0,6,10,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425814 : Forces 13 101 15 [1,8,14,7,4,0,6,10,13,12,3,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step425815 : Forces 13 101 15 [1,8,0,7,4,14,6,10,13,12,3,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step389840 : Forces 13 101 14 [1,8,0,7,4,0,6,10,13,12,3,2] [] Required := by
  refine splitGap ?_ step425813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425814⟩, True.intro⟩, True.intro⟩, step425815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322198 : Forces 13 101 13 [1,8,0,7,4,0,6,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step389837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389838⟩, True.intro⟩, True.intro⟩, step389839⟩, True.intro⟩, True.intro⟩, step389840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228639 : Forces 13 101 12 [1,8,0,7,4,0,6,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step322194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322195⟩, True.intro⟩, True.intro⟩, step322196⟩, True.intro⟩, True.intro⟩, step322197⟩, step322198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149846 : Forces 13 101 11 [1,8,0,7,4,0,6,10,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step228639
  decide +kernel

theorem step322199 : Forces 13 101 13 [1,8,0,7,4,0,6,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322200 : Forces 13 101 13 [1,8,12,7,4,0,6,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step389841 : Forces 13 101 14 [1,8,0,7,4,12,6,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389842 : Forces 13 101 14 [1,8,13,7,4,12,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step389843 : Forces 13 101 14 [1,8,0,7,4,12,6,13,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389844 : Forces 13 101 14 [1,8,0,7,4,12,6,0,10,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step322201 : Forces 13 101 13 [1,8,0,7,4,12,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step389841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389843⟩, True.intro⟩, step389844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389845 : Forces 13 101 14 [1,8,0,7,4,0,6,12,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389846 : Forces 13 101 14 [1,8,13,7,4,0,6,12,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425816 : Forces 13 101 15 [1,8,0,7,4,13,6,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425817 : Forces 13 101 15 [1,8,14,7,4,13,6,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step425818 : Forces 13 101 15 [1,8,0,7,4,13,6,12,10,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389847 : Forces 13 101 14 [1,8,0,7,4,13,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389848 : Forces 13 101 14 [1,8,0,7,4,0,6,12,10,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322202 : Forces 13 101 13 [1,8,0,7,4,0,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step389845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389846⟩, True.intro⟩, True.intro⟩, step389847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389849 : Forces 13 101 14 [1,8,0,7,4,0,6,0,10,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389850 : Forces 13 101 14 [1,8,13,7,4,0,6,0,10,12,3,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step389851 : Forces 13 101 14 [1,8,0,7,4,13,6,0,10,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425819 : Forces 13 101 15 [1,8,0,7,4,0,6,13,10,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425820 : Forces 13 101 15 [1,8,14,7,4,0,6,13,10,12,3,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step425821 : Forces 13 101 15 [1,8,0,7,4,14,6,13,10,12,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step389852 : Forces 13 101 14 [1,8,0,7,4,0,6,13,10,12,3,2] [] Required := by
  refine splitGap ?_ step425819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425820⟩, True.intro⟩, True.intro⟩, step425821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322203 : Forces 13 101 13 [1,8,0,7,4,0,6,0,10,12,3,2] [] Required := by
  refine splitGap ?_ step389849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389850⟩, True.intro⟩, True.intro⟩, step389851⟩, True.intro⟩, step389852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228640 : Forces 13 101 12 [1,8,0,7,4,0,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step322199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322200⟩, True.intro⟩, True.intro⟩, step322201⟩, True.intro⟩, step322202⟩, True.intro⟩, step322203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149847 : Forces 13 101 11 [1,8,0,7,4,0,6,0,10,0,3,2] [] Required := by
  refine advance 3 5 ?_ step228640
  decide +kernel

theorem step322204 : Forces 13 101 13 [1,8,0,7,4,0,6,0,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322205 : Forces 13 101 13 [1,8,12,7,4,0,6,0,0,10,3,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step322206 : Forces 13 101 13 [1,8,0,7,4,12,6,0,0,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x194c841c420c2c418820c2),(1,p 0x1344841c18c6),(2,p 0x264210)] ?_
  decide +kernel

theorem step425822 : Forces 13 101 15 [1,8,0,7,4,0,6,12,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448568 : Forces 13 101 17 [1,8,14,7,4,0,6,12,0,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448569 : Forces 13 101 17 [1,8,14,7,4,16,6,12,0,10,3,2] [] Required := by
  refine collision 0 5 5 8 34 ?_
  decide +kernel

theorem step448570 : Forces 13 101 17 [1,8,14,7,4,0,6,12,16,10,3,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step442054 : Forces 13 101 16 [1,8,14,7,4,0,6,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step448568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448569⟩, True.intro⟩, True.intro⟩, step448570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425823 : Forces 13 101 15 [1,8,14,7,4,0,6,12,0,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442054
  decide +kernel

theorem step425824 : Forces 13 101 15 [1,8,0,7,4,14,6,12,0,10,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step448571 : Forces 13 101 17 [1,8,0,7,4,0,6,12,14,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448572 : Forces 13 101 17 [1,8,16,7,4,0,6,12,14,10,3,2] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step448573 : Forces 13 101 17 [1,8,0,7,4,16,6,12,14,10,3,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step442055 : Forces 13 101 16 [1,8,0,7,4,0,6,12,14,10,3,2] [] Required := by
  refine splitGap ?_ step448571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448572⟩, True.intro⟩, True.intro⟩, step448573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425825 : Forces 13 101 15 [1,8,0,7,4,0,6,12,14,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442055
  decide +kernel

theorem step389853 : Forces 13 101 14 [1,8,0,7,4,0,6,12,0,10,3,2] [] Required := by
  refine splitGap ?_ step425822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425823⟩, True.intro⟩, True.intro⟩, step425824⟩, True.intro⟩, True.intro⟩, step425825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322207 : Forces 13 101 13 [1,8,0,7,4,0,6,12,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step389853
  decide +kernel

theorem step425826 : Forces 13 101 15 [1,8,0,7,4,0,6,0,12,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step425827 : Forces 13 101 15 [1,8,14,7,4,0,6,0,12,10,3,2] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step425828 : Forces 13 101 15 [1,8,0,7,4,14,6,0,12,10,3,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step448574 : Forces 13 101 17 [1,8,0,7,4,0,6,14,12,10,3,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step448575 : Forces 13 101 17 [1,8,16,7,4,0,6,14,12,10,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step448576 : Forces 13 101 17 [1,8,0,7,4,16,6,14,12,10,3,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step442056 : Forces 13 101 16 [1,8,0,7,4,0,6,14,12,10,3,2] [] Required := by
  refine splitGap ?_ step448574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448575⟩, True.intro⟩, True.intro⟩, step448576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425829 : Forces 13 101 15 [1,8,0,7,4,0,6,14,12,10,3,2] [] Required := by
  refine advance 9 12 ?_ step442056
  decide +kernel

theorem step389854 : Forces 13 101 14 [1,8,0,7,4,0,6,0,12,10,3,2] [] Required := by
  refine splitGap ?_ step425826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425827⟩, True.intro⟩, True.intro⟩, step425828⟩, True.intro⟩, step425829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322208 : Forces 13 101 13 [1,8,0,7,4,0,6,0,12,10,3,2] [] Required := by
  refine advance 9 11 ?_ step389854
  decide +kernel

theorem step228641 : Forces 13 101 12 [1,8,0,7,4,0,6,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step322204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322205⟩, True.intro⟩, True.intro⟩, step322206⟩, True.intro⟩, step322207⟩, step322208⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149848 : Forces 13 101 11 [1,8,0,7,4,0,6,0,0,10,3,2] [] Required := by
  refine advance 3 5 ?_ step228641
  decide +kernel

theorem step87767 : Forces 13 101 10 [1,8,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149844⟩, True.intro⟩, True.intro⟩, step149845⟩, True.intro⟩, step149846⟩, step149847⟩, step149848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42399 : Forces 13 101 9 [1,8,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87767
  decide +kernel

theorem step42400 : Forces 13 101 9 [1,0,8,7,4,0,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step42401 : Forces 13 101 9 [1,0,0,7,4,8,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step87768 : Forces 13 101 10 [1,0,0,7,4,0,6,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step322209 : Forces 13 101 13 [1,9,0,7,4,0,6,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389855 : Forces 13 101 14 [1,9,12,7,4,0,6,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step389856 : Forces 13 101 14 [1,9,12,7,4,13,6,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step389857 : Forces 13 101 14 [1,9,12,7,4,0,6,8,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step442057 : Forces 13 101 16 [1,9,12,7,4,0,6,8,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step442058 : Forces 13 101 16 [1,9,12,7,4,15,6,8,0,13,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step442059 : Forces 13 101 16 [1,9,12,7,4,0,6,8,15,13,3,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step425830 : Forces 13 101 15 [1,9,12,7,4,0,6,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step442057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442058⟩, True.intro⟩, True.intro⟩, step442059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389858 : Forces 13 101 14 [1,9,12,7,4,0,6,8,0,13,3,2] [] Required := by
  refine advance 6 8 ?_ step425830
  decide +kernel

theorem step322210 : Forces 13 101 13 [1,9,12,7,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step389855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389856⟩, True.intro⟩, True.intro⟩, step389857⟩, step389858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322211 : Forces 13 101 13 [1,9,0,7,4,12,6,8,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2)] ?_
  decide +kernel

theorem step389859 : Forces 13 101 14 [1,9,0,7,4,0,6,8,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389860 : Forces 13 101 14 [1,9,13,7,4,0,6,8,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step389861 : Forces 13 101 14 [1,9,0,7,4,13,6,8,12,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x64c524629034518828c2),(477,p 0xc52818c6)] ?_
  decide +kernel

theorem step389862 : Forces 13 101 14 [1,9,0,7,4,0,6,8,12,13,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step322212 : Forces 13 101 13 [1,9,0,7,4,0,6,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step389859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389860⟩, True.intro⟩, True.intro⟩, step389861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389863 : Forces 13 101 14 [1,9,0,7,4,0,6,8,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448577 : Forces 13 101 17 [1,9,13,7,4,0,6,8,0,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448578 : Forces 13 101 17 [1,9,13,7,4,16,6,8,0,12,3,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step448579 : Forces 13 101 17 [1,9,13,7,4,0,6,8,16,12,3,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step442060 : Forces 13 101 16 [1,9,13,7,4,0,6,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step448577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448578⟩, True.intro⟩, True.intro⟩, step448579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425831 : Forces 13 101 15 [1,9,13,7,4,0,6,8,0,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442060
  decide +kernel

theorem step389864 : Forces 13 101 14 [1,9,13,7,4,0,6,8,0,12,3,2] [] Required := by
  refine advance 6 8 ?_ step425831
  decide +kernel

theorem step389865 : Forces 13 101 14 [1,9,0,7,4,13,6,8,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step389866 : Forces 13 101 14 [1,9,0,7,4,0,6,8,13,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step322213 : Forces 13 101 13 [1,9,0,7,4,0,6,8,0,12,3,2] [] Required := by
  refine splitGap ?_ step389863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389864⟩, True.intro⟩, True.intro⟩, step389865⟩, True.intro⟩, True.intro⟩, step389866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228642 : Forces 13 101 12 [1,9,0,7,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step322209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322210⟩, True.intro⟩, True.intro⟩, step322211⟩, True.intro⟩, True.intro⟩, step322212⟩, step322213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149849 : Forces 13 101 11 [1,9,0,7,4,0,6,8,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step228642
  decide +kernel

theorem step87769 : Forces 13 101 10 [1,9,0,7,4,0,6,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149849
  decide +kernel

theorem step87770 : Forces 13 101 10 [1,0,9,7,4,0,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0524e448314398818c3162882),(416,p 0x1964b4a04a4e448314398818c3162882),(417,p 0xcb24a50252722398a18c4162882)] ?_
  decide +kernel

theorem step87771 : Forces 13 101 10 [1,0,0,7,4,9,6,8,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step87772 : Forces 13 101 10 [1,0,0,7,4,0,6,8,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87773 : Forces 13 101 10 [1,0,0,7,4,0,6,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42402 : Forces 13 101 9 [1,0,0,7,4,0,6,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87769⟩, step87770⟩, True.intro⟩, True.intro⟩, step87771⟩, True.intro⟩, True.intro⟩, step87772⟩, step87773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87774 : Forces 13 101 10 [1,0,0,7,4,0,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step322214 : Forces 13 101 13 [1,9,0,7,4,0,6,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step322215 : Forces 13 101 13 [1,9,12,7,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step389867 : Forces 13 101 14 [1,9,0,7,4,12,6,0,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389868 : Forces 13 101 14 [1,9,13,7,4,12,6,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 7 22 ?_
  decide +kernel

theorem step389869 : Forces 13 101 14 [1,9,0,7,4,12,6,13,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step389870 : Forces 13 101 14 [1,9,0,7,4,12,6,0,8,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step322216 : Forces 13 101 13 [1,9,0,7,4,12,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step389867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389869⟩, True.intro⟩, step389870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389871 : Forces 13 101 14 [1,9,0,7,4,0,6,12,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389872 : Forces 13 101 14 [1,9,13,7,4,0,6,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step389873 : Forces 13 101 14 [1,9,0,7,4,13,6,12,8,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step389874 : Forces 13 101 14 [1,9,0,7,4,0,6,12,8,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step322217 : Forces 13 101 13 [1,9,0,7,4,0,6,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step389871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389872⟩, True.intro⟩, True.intro⟩, step389873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389875 : Forces 13 101 14 [1,9,0,7,4,0,6,0,8,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389876 : Forces 13 101 14 [1,9,13,7,4,0,6,0,8,12,3,2] [] Required := by
  refine collision 0 3 8 11 23 ?_
  decide +kernel

theorem step389877 : Forces 13 101 14 [1,9,0,7,4,13,6,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step389878 : Forces 13 101 14 [1,9,0,7,4,0,6,13,8,12,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step322218 : Forces 13 101 13 [1,9,0,7,4,0,6,0,8,12,3,2] [] Required := by
  refine splitGap ?_ step389875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389876⟩, True.intro⟩, True.intro⟩, step389877⟩, True.intro⟩, step389878⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228643 : Forces 13 101 12 [1,9,0,7,4,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step322214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322215⟩, True.intro⟩, True.intro⟩, step322216⟩, True.intro⟩, step322217⟩, True.intro⟩, step322218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149850 : Forces 13 101 11 [1,9,0,7,4,0,6,0,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step228643
  decide +kernel

theorem step87775 : Forces 13 101 10 [1,9,0,7,4,0,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149850
  decide +kernel

theorem step87776 : Forces 13 101 10 [1,0,9,7,4,0,6,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step87777 : Forces 13 101 10 [1,0,0,7,4,9,6,0,8,0,3,2] [] Required := by
  refine priced 5002 [(166,p 0x19314932620e290612828941079a3082),(379,p 0x64c52499283884185922082),(95,p 0x3262924c841c48a1082)] ?_
  decide +kernel

theorem step87778 : Forces 13 101 10 [1,0,0,7,4,0,6,9,8,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step87779 : Forces 13 101 10 [1,0,0,7,4,0,6,0,8,9,3,2] [] Required := by
  refine priced 10000 [(364,p 0x64b41c88e62873105962882),(181,p 0x54941c78e62873105922082),(910,p 0x54941c78e628731058e1882),(181,p 0x54941c78e628631058e1882)] ?_
  decide +kernel

theorem step42403 : Forces 13 101 9 [1,0,0,7,4,0,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87775⟩, step87776⟩, True.intro⟩, True.intro⟩, step87777⟩, True.intro⟩, step87778⟩, True.intro⟩, step87779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42404 : Forces 13 101 9 [1,0,0,7,4,0,6,0,0,8,3,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step19158 : Forces 13 101 8 [1,0,0,7,4,0,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42399⟩, step42400⟩, True.intro⟩, True.intro⟩, step42401⟩, True.intro⟩, step42402⟩, step42403⟩, step42404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42405 : Forces 13 101 9 [1,0,0,0,4,7,6,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step149851 : Forces 13 101 11 [1,8,0,0,4,7,6,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step149852 : Forces 13 101 11 [1,8,10,0,4,7,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x19653250712830841478c41852082902),(2381,p 0x65344841c2908),(1905,p 0x264210),(2381,p 0x4a52)] ?_
  decide +kernel

theorem step149853 : Forces 13 101 11 [1,8,0,10,4,7,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(588,p 0x196592d0712830941442083c618830c2),(1765,p 0x174c842018c6),(588,p 0x94a418c6)] ?_
  decide +kernel

theorem step149854 : Forces 13 101 11 [1,8,0,0,4,7,6,10,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e312618929344718838c2),(5,p 0x32992940b1c318818c2),(2,p 0x25291618c6)] ?_
  decide +kernel

theorem step322219 : Forces 13 101 13 [1,8,0,0,4,7,6,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step425832 : Forces 13 101 15 [1,8,12,0,4,7,6,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442061 : Forces 13 101 16 [1,8,12,14,4,7,6,0,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442062 : Forces 13 101 16 [1,8,12,14,4,7,6,15,10,0,3,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step442063 : Forces 13 101 16 [1,8,12,14,4,7,6,0,10,15,3,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step425833 : Forces 13 101 15 [1,8,12,14,4,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step442061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442062⟩, True.intro⟩, step442063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425834 : Forces 13 101 15 [1,8,12,0,4,7,6,14,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425835 : Forces 13 101 15 [1,8,12,0,4,7,6,0,10,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step389879 : Forces 13 101 14 [1,8,12,0,4,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step425832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425834⟩, True.intro⟩, step425835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322220 : Forces 13 101 13 [1,8,12,0,4,7,6,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389879
  decide +kernel

theorem step425836 : Forces 13 101 15 [1,8,0,12,4,7,6,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425837 : Forces 13 101 15 [1,8,14,12,4,7,6,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 6 23 ?_
  decide +kernel

theorem step442064 : Forces 13 101 16 [1,8,0,12,4,7,6,14,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step442065 : Forces 13 101 16 [1,8,15,12,4,7,6,14,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 24 ?_
  decide +kernel

theorem step442066 : Forces 13 101 16 [1,8,0,12,4,7,6,14,10,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step425838 : Forces 13 101 15 [1,8,0,12,4,7,6,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step442064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425839 : Forces 13 101 15 [1,8,0,12,4,7,6,0,10,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step389880 : Forces 13 101 14 [1,8,0,12,4,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step425836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425838⟩, True.intro⟩, step425839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322221 : Forces 13 101 13 [1,8,0,12,4,7,6,0,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389880
  decide +kernel

theorem step425840 : Forces 13 101 15 [1,8,0,0,4,7,6,12,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step425841 : Forces 13 101 15 [1,8,14,0,4,7,6,12,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step425842 : Forces 13 101 15 [1,8,0,14,4,7,6,12,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425843 : Forces 13 101 15 [1,8,0,0,4,7,6,12,10,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step389881 : Forces 13 101 14 [1,8,0,0,4,7,6,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step425840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425841⟩, step425842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322222 : Forces 13 101 13 [1,8,0,0,4,7,6,12,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389881
  decide +kernel

theorem step322223 : Forces 13 101 13 [1,8,0,0,4,7,6,0,10,12,3,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step228644 : Forces 13 101 12 [1,8,0,0,4,7,6,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step322219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322220⟩, step322221⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322222⟩, True.intro⟩, step322223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149855 : Forces 13 101 11 [1,8,0,0,4,7,6,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228644
  decide +kernel

theorem step149856 : Forces 13 101 11 [1,8,0,0,4,7,6,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step87780 : Forces 13 101 10 [1,8,0,0,4,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149852⟩, step149853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149854⟩, step149855⟩, step149856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42406 : Forces 13 101 9 [1,8,0,0,4,7,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87780
  decide +kernel

theorem step87781 : Forces 13 101 10 [1,0,8,0,4,7,6,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step87782 : Forces 13 101 10 [1,9,8,0,4,7,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step87783 : Forces 13 101 10 [1,0,8,9,4,7,6,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step87784 : Forces 13 101 10 [1,0,8,0,4,7,6,9,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e25261292911c83162882),(1,p 0x653252812938b10830e1882),(2,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step149857 : Forces 13 101 11 [1,0,8,0,4,7,6,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149858 : Forces 13 101 11 [1,10,8,0,4,7,6,0,9,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step149859 : Forces 13 101 11 [1,0,8,10,4,7,6,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step149860 : Forces 13 101 11 [1,0,8,0,4,7,6,10,9,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step149861 : Forces 13 101 11 [1,0,8,0,4,7,6,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step87785 : Forces 13 101 10 [1,0,8,0,4,7,6,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149858⟩, True.intro⟩, step149859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149860⟩, True.intro⟩, step149861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87786 : Forces 13 101 10 [1,0,8,0,4,7,6,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step42407 : Forces 13 101 9 [1,0,8,0,4,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87782⟩, True.intro⟩, step87783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87784⟩, step87785⟩, step87786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42408 : Forces 13 101 9 [1,0,0,8,4,7,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step42409 : Forces 13 101 9 [1,0,0,0,4,7,6,8,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step87787 : Forces 13 101 10 [1,0,0,0,4,7,6,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step322224 : Forces 13 101 13 [1,9,0,0,4,7,6,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step425844 : Forces 13 101 15 [1,9,12,0,4,7,6,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step442067 : Forces 13 101 16 [1,9,12,14,4,7,6,0,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step442068 : Forces 13 101 16 [1,9,12,14,4,7,6,15,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step442069 : Forces 13 101 16 [1,9,12,14,4,7,6,0,8,15,3,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step425845 : Forces 13 101 15 [1,9,12,14,4,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step442067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step442068⟩, True.intro⟩, step442069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425846 : Forces 13 101 15 [1,9,12,0,4,7,6,14,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425847 : Forces 13 101 15 [1,9,12,0,4,7,6,0,8,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step389882 : Forces 13 101 14 [1,9,12,0,4,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step425844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425846⟩, True.intro⟩, step425847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322225 : Forces 13 101 13 [1,9,12,0,4,7,6,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389882
  decide +kernel

theorem step425848 : Forces 13 101 15 [1,9,0,12,4,7,6,0,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425849 : Forces 13 101 15 [1,9,14,12,4,7,6,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step425850 : Forces 13 101 15 [1,9,0,12,4,7,6,14,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262922c318818c2)] ?_
  decide +kernel

theorem step425851 : Forces 13 101 15 [1,9,0,12,4,7,6,0,8,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step389883 : Forces 13 101 14 [1,9,0,12,4,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step425848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425850⟩, True.intro⟩, step425851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step322226 : Forces 13 101 13 [1,9,0,12,4,7,6,0,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step389883
  decide +kernel

theorem step322227 : Forces 13 101 13 [1,9,0,0,4,7,6,12,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xc98a48f2c318818c2)] ?_
  decide +kernel

theorem step322228 : Forces 13 101 13 [1,9,0,0,4,7,6,0,8,12,3,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step228645 : Forces 13 101 12 [1,9,0,0,4,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step322224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step322225⟩, step322226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step322227⟩, True.intro⟩, step322228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149862 : Forces 13 101 11 [1,9,0,0,4,7,6,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step228645
  decide +kernel

theorem step87788 : Forces 13 101 10 [1,9,0,0,4,7,6,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149862
  decide +kernel

theorem step149863 : Forces 13 101 11 [1,0,9,0,4,7,6,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step149864 : Forces 13 101 11 [1,10,9,0,4,7,6,0,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step149865 : Forces 13 101 11 [1,0,9,10,4,7,6,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step149866 : Forces 13 101 11 [1,0,9,0,4,7,6,10,8,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0xc98a48c520628e314618a29320831e3882),(416,p 0xc98a48d14830e1882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step149867 : Forces 13 101 11 [1,0,9,0,4,7,6,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step87789 : Forces 13 101 10 [1,0,9,0,4,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step149863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149864⟩, True.intro⟩, step149865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149866⟩, True.intro⟩, step149867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87790 : Forces 13 101 10 [1,0,0,9,4,7,6,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step87791 : Forces 13 101 10 [1,0,0,0,4,7,6,9,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step87792 : Forces 13 101 10 [1,0,0,0,4,7,6,0,8,9,3,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step42410 : Forces 13 101 9 [1,0,0,0,4,7,6,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step87787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87788⟩, step87789⟩, step87790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87791⟩, True.intro⟩, step87792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42411 : Forces 13 101 9 [1,0,0,0,4,7,6,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19159 : Forces 13 101 8 [1,0,0,0,4,7,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42406⟩, step42407⟩, step42408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42409⟩, step42410⟩, step42411⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
