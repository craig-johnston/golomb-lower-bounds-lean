import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20283 : Forces 13 101 8 [3,1,0,0,5,0,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step20284 : Forces 13 101 8 [3,1,7,0,5,0,0,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

theorem step94689 : Forces 13 101 10 [3,1,0,7,5,0,0,0,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step94690 : Forces 13 101 10 [3,1,9,7,5,0,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step94691 : Forces 13 101 10 [3,1,0,7,5,9,0,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32caa990730739439c82c518828c2),(2,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step158948 : Forces 13 101 11 [3,1,0,7,5,0,9,0,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step158949 : Forces 13 101 11 [3,1,10,7,5,0,9,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step158950 : Forces 13 101 11 [3,1,0,7,5,10,9,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step242749 : Forces 13 101 12 [3,1,0,7,5,0,9,10,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242750 : Forces 13 101 12 [3,1,11,7,5,0,9,10,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step242751 : Forces 13 101 12 [3,1,0,7,5,11,9,10,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step398049 : Forces 13 101 14 [3,1,0,7,5,0,9,10,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step398050 : Forces 13 101 14 [3,1,13,7,5,0,9,10,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step398051 : Forces 13 101 14 [3,1,0,7,5,13,9,10,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step398052 : Forces 13 101 14 [3,1,0,7,5,0,9,10,11,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338503 : Forces 13 101 13 [3,1,0,7,5,0,9,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step398049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398050⟩, True.intro⟩, True.intro⟩, step398051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242752 : Forces 13 101 12 [3,1,0,7,5,0,9,10,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step338503
  decide +kernel

theorem step242753 : Forces 13 101 12 [3,1,0,7,5,0,9,10,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158951 : Forces 13 101 11 [3,1,0,7,5,0,9,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step242749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242750⟩, True.intro⟩, True.intro⟩, step242751⟩, True.intro⟩, True.intro⟩, step242752⟩, step242753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242754 : Forces 13 101 12 [3,1,0,7,5,0,9,0,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242755 : Forces 13 101 12 [3,1,11,7,5,0,9,0,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step242756 : Forces 13 101 12 [3,1,0,7,5,11,9,0,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step398053 : Forces 13 101 14 [3,1,0,7,5,0,9,11,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step398054 : Forces 13 101 14 [3,1,13,7,5,0,9,11,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step398055 : Forces 13 101 14 [3,1,0,7,5,13,9,11,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step398056 : Forces 13 101 14 [3,1,0,7,5,0,9,11,10,13,6,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step338504 : Forces 13 101 13 [3,1,0,7,5,0,9,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step398053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398054⟩, True.intro⟩, True.intro⟩, step398055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242757 : Forces 13 101 12 [3,1,0,7,5,0,9,11,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step338504
  decide +kernel

theorem step242758 : Forces 13 101 12 [3,1,0,7,5,0,9,0,10,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step158952 : Forces 13 101 11 [3,1,0,7,5,0,9,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step242754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242755⟩, True.intro⟩, True.intro⟩, step242756⟩, True.intro⟩, step242757⟩, True.intro⟩, step242758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242759 : Forces 13 101 12 [3,1,0,7,5,0,9,0,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242760 : Forces 13 101 12 [3,1,11,7,5,0,9,0,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step242761 : Forces 13 101 12 [3,1,0,7,5,11,9,0,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step398057 : Forces 13 101 14 [3,1,0,7,5,0,9,11,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step398058 : Forces 13 101 14 [3,1,13,7,5,0,9,11,0,10,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step398059 : Forces 13 101 14 [3,1,0,7,5,13,9,11,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step429877 : Forces 13 101 15 [3,1,0,7,5,0,9,11,13,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429878 : Forces 13 101 15 [3,1,14,7,5,0,9,11,13,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step429879 : Forces 13 101 15 [3,1,0,7,5,14,9,11,13,10,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step398060 : Forces 13 101 14 [3,1,0,7,5,0,9,11,13,10,6,2] [] Required := by
  refine splitGap ?_ step429877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429878⟩, True.intro⟩, True.intro⟩, step429879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338505 : Forces 13 101 13 [3,1,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine splitGap ?_ step398057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398058⟩, True.intro⟩, True.intro⟩, step398059⟩, True.intro⟩, True.intro⟩, step398060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242762 : Forces 13 101 12 [3,1,0,7,5,0,9,11,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step338505
  decide +kernel

theorem step242763 : Forces 13 101 12 [3,1,0,7,5,0,9,0,11,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step158953 : Forces 13 101 11 [3,1,0,7,5,0,9,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step242759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242760⟩, True.intro⟩, True.intro⟩, step242761⟩, True.intro⟩, step242762⟩, step242763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94692 : Forces 13 101 10 [3,1,0,7,5,0,9,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step158948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158949⟩, True.intro⟩, True.intro⟩, step158950⟩, True.intro⟩, step158951⟩, step158952⟩, step158953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158954 : Forces 13 101 11 [3,1,0,7,5,0,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step158955 : Forces 13 101 11 [3,1,10,7,5,0,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step158956 : Forces 13 101 11 [3,1,0,7,5,10,0,9,0,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step242764 : Forces 13 101 12 [3,1,0,7,5,0,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242765 : Forces 13 101 12 [3,1,11,7,5,0,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step242766 : Forces 13 101 12 [3,1,0,7,5,11,10,9,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step398061 : Forces 13 101 14 [3,1,0,7,5,0,10,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step398062 : Forces 13 101 14 [3,1,13,7,5,0,10,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step429880 : Forces 13 101 15 [3,1,0,7,5,13,10,9,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429881 : Forces 13 101 15 [3,1,14,7,5,13,10,9,11,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step429882 : Forces 13 101 15 [3,1,0,7,5,13,10,9,11,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step398063 : Forces 13 101 14 [3,1,0,7,5,13,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step429880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398064 : Forces 13 101 14 [3,1,0,7,5,0,10,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338506 : Forces 13 101 13 [3,1,0,7,5,0,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step398061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398062⟩, True.intro⟩, True.intro⟩, step398063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242767 : Forces 13 101 12 [3,1,0,7,5,0,10,9,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step338506
  decide +kernel

theorem step242768 : Forces 13 101 12 [3,1,0,7,5,0,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step158957 : Forces 13 101 11 [3,1,0,7,5,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step242764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242765⟩, True.intro⟩, True.intro⟩, step242766⟩, True.intro⟩, True.intro⟩, step242767⟩, step242768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242769 : Forces 13 101 12 [3,1,0,7,5,0,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242770 : Forces 13 101 12 [3,1,11,7,5,0,0,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step242771 : Forces 13 101 12 [3,1,0,7,5,11,0,9,10,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0xc98a48c520a92730839441c834618830c2),(476,p 0xc98a48c520990730839439c82c518828c2),(953,p 0xa52839ce)] ?_
  decide +kernel

theorem step398065 : Forces 13 101 14 [3,1,0,7,5,0,11,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step398066 : Forces 13 101 14 [3,1,13,7,5,0,11,9,10,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step429883 : Forces 13 101 15 [3,1,0,7,5,13,11,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429884 : Forces 13 101 15 [3,1,14,7,5,13,11,9,10,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step429885 : Forces 13 101 15 [3,1,0,7,5,13,11,9,10,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step398067 : Forces 13 101 14 [3,1,0,7,5,13,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step429883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398068 : Forces 13 101 14 [3,1,0,7,5,0,11,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step338507 : Forces 13 101 13 [3,1,0,7,5,0,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step398065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398066⟩, True.intro⟩, True.intro⟩, step398067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242772 : Forces 13 101 12 [3,1,0,7,5,0,11,9,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step338507
  decide +kernel

theorem step242773 : Forces 13 101 12 [3,1,0,7,5,0,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158958 : Forces 13 101 11 [3,1,0,7,5,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step242769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242770⟩, True.intro⟩, True.intro⟩, step242771⟩, step242772⟩, True.intro⟩, True.intro⟩, step242773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242774 : Forces 13 101 12 [3,1,0,7,5,0,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step242775 : Forces 13 101 12 [3,1,11,7,5,0,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step242776 : Forces 13 101 12 [3,1,0,7,5,11,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step398069 : Forces 13 101 14 [3,1,0,7,5,0,11,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step398070 : Forces 13 101 14 [3,1,13,7,5,0,11,9,0,10,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step398071 : Forces 13 101 14 [3,1,0,7,5,13,11,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step398072 : Forces 13 101 14 [3,1,0,7,5,0,11,9,13,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step338508 : Forces 13 101 13 [3,1,0,7,5,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step398069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398070⟩, True.intro⟩, True.intro⟩, step398071⟩, True.intro⟩, True.intro⟩, step398072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242777 : Forces 13 101 12 [3,1,0,7,5,0,11,9,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step338508
  decide +kernel

theorem step242778 : Forces 13 101 12 [3,1,0,7,5,0,0,9,11,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step158959 : Forces 13 101 11 [3,1,0,7,5,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step242774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242775⟩, True.intro⟩, True.intro⟩, step242776⟩, step242777⟩, True.intro⟩, step242778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94693 : Forces 13 101 10 [3,1,0,7,5,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step158954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158955⟩, True.intro⟩, True.intro⟩, step158956⟩, step158957⟩, True.intro⟩, step158958⟩, step158959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158960 : Forces 13 101 11 [3,1,0,7,5,0,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step158961 : Forces 13 101 11 [3,1,10,7,5,0,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step158962 : Forces 13 101 11 [3,1,0,7,5,10,0,0,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314932992730839439c834618828c2),(1,p 0x1931492a990730739439c82c518828c2),(4,p 0x294a2239ce)] ?_
  decide +kernel

theorem step242779 : Forces 13 101 12 [3,1,0,7,5,0,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242780 : Forces 13 101 12 [3,1,11,7,5,0,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step242781 : Forces 13 101 12 [3,1,0,7,5,11,10,0,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x32629254941c420c2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step398073 : Forces 13 101 14 [3,1,0,7,5,0,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step398074 : Forces 13 101 14 [3,1,13,7,5,0,10,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step429886 : Forces 13 101 15 [3,1,0,7,5,13,10,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429887 : Forces 13 101 15 [3,1,14,7,5,13,10,11,9,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step429888 : Forces 13 101 15 [3,1,0,7,5,13,10,11,9,14,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step398075 : Forces 13 101 14 [3,1,0,7,5,13,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step429886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398076 : Forces 13 101 14 [3,1,0,7,5,0,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338509 : Forces 13 101 13 [3,1,0,7,5,0,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step398073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398074⟩, True.intro⟩, True.intro⟩, step398075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242782 : Forces 13 101 12 [3,1,0,7,5,0,10,11,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step338509
  decide +kernel

theorem step242783 : Forces 13 101 12 [3,1,0,7,5,0,10,0,9,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step158963 : Forces 13 101 11 [3,1,0,7,5,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step242779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242780⟩, True.intro⟩, True.intro⟩, step242781⟩, True.intro⟩, step242782⟩, True.intro⟩, step242783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242784 : Forces 13 101 12 [3,1,0,7,5,0,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242785 : Forces 13 101 12 [3,1,11,7,5,0,0,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step242786 : Forces 13 101 12 [3,1,0,7,5,11,0,10,9,0,6,2] [] Required := by
  refine priced 9997 [(476,p 0xc98a48c520a92730839441c834618830c2),(476,p 0xc98a48c520990730839439c82c518828c2),(953,p 0xa52839ce)] ?_
  decide +kernel

theorem step398077 : Forces 13 101 14 [3,1,0,7,5,0,11,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step398078 : Forces 13 101 14 [3,1,13,7,5,0,11,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step429889 : Forces 13 101 15 [3,1,0,7,5,13,11,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step429890 : Forces 13 101 15 [3,1,14,7,5,13,11,10,9,0,6,2] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step429891 : Forces 13 101 15 [3,1,0,7,5,13,11,10,9,14,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step398079 : Forces 13 101 14 [3,1,0,7,5,13,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step429889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398080 : Forces 13 101 14 [3,1,0,7,5,0,11,10,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step338510 : Forces 13 101 13 [3,1,0,7,5,0,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step398077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398078⟩, True.intro⟩, True.intro⟩, step398079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242787 : Forces 13 101 12 [3,1,0,7,5,0,11,10,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step338510
  decide +kernel

theorem step242788 : Forces 13 101 12 [3,1,0,7,5,0,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step158964 : Forces 13 101 11 [3,1,0,7,5,0,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step242784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242785⟩, True.intro⟩, True.intro⟩, step242786⟩, step242787⟩, True.intro⟩, True.intro⟩, step242788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158965 : Forces 13 101 11 [3,1,0,7,5,0,0,0,9,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step94694 : Forces 13 101 10 [3,1,0,7,5,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step158960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158961⟩, True.intro⟩, True.intro⟩, step158962⟩, step158963⟩, step158964⟩, True.intro⟩, step158965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158966 : Forces 13 101 11 [3,1,0,7,5,0,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step158967 : Forces 13 101 11 [3,1,10,7,5,0,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step158968 : Forces 13 101 11 [3,1,0,7,5,10,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step242789 : Forces 13 101 12 [3,1,0,7,5,0,10,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step242790 : Forces 13 101 12 [3,1,11,7,5,0,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step242791 : Forces 13 101 12 [3,1,0,7,5,11,10,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step398081 : Forces 13 101 14 [3,1,0,7,5,0,10,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step398082 : Forces 13 101 14 [3,1,13,7,5,0,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429892 : Forces 13 101 15 [3,1,0,7,5,13,10,11,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429893 : Forces 13 101 15 [3,1,14,7,5,13,10,11,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429894 : Forces 13 101 15 [3,1,0,7,5,13,10,11,14,9,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step398083 : Forces 13 101 14 [3,1,0,7,5,13,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step429892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429895 : Forces 13 101 15 [3,1,0,7,5,0,10,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step429896 : Forces 13 101 15 [3,1,14,7,5,0,10,11,13,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429897 : Forces 13 101 15 [3,1,0,7,5,14,10,11,13,9,6,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step398084 : Forces 13 101 14 [3,1,0,7,5,0,10,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step429895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429896⟩, True.intro⟩, True.intro⟩, step429897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338511 : Forces 13 101 13 [3,1,0,7,5,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step398081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398082⟩, True.intro⟩, True.intro⟩, step398083⟩, True.intro⟩, True.intro⟩, step398084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242792 : Forces 13 101 12 [3,1,0,7,5,0,10,11,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step338511
  decide +kernel

theorem step242793 : Forces 13 101 12 [3,1,0,7,5,0,10,0,11,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step158969 : Forces 13 101 11 [3,1,0,7,5,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step242789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242790⟩, True.intro⟩, True.intro⟩, step242791⟩, True.intro⟩, step242792⟩, step242793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242794 : Forces 13 101 12 [3,1,0,7,5,0,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step242795 : Forces 13 101 12 [3,1,11,7,5,0,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step398085 : Forces 13 101 14 [3,1,0,7,5,11,0,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step398086 : Forces 13 101 14 [3,1,13,7,5,11,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398087 : Forces 13 101 14 [3,1,0,7,5,11,13,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step398088 : Forces 13 101 14 [3,1,0,7,5,11,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step338512 : Forces 13 101 13 [3,1,0,7,5,11,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step398085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step398087⟩, True.intro⟩, step398088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242796 : Forces 13 101 12 [3,1,0,7,5,11,0,10,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step338512
  decide +kernel

theorem step398089 : Forces 13 101 14 [3,1,0,7,5,0,11,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step398090 : Forces 13 101 14 [3,1,13,7,5,0,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step429898 : Forces 13 101 15 [3,1,0,7,5,13,11,10,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429899 : Forces 13 101 15 [3,1,14,7,5,13,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429900 : Forces 13 101 15 [3,1,0,7,5,13,11,10,14,9,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step398091 : Forces 13 101 14 [3,1,0,7,5,13,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step429898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step398092 : Forces 13 101 14 [3,1,0,7,5,0,11,10,13,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step338513 : Forces 13 101 13 [3,1,0,7,5,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step398089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398090⟩, True.intro⟩, True.intro⟩, step398091⟩, True.intro⟩, True.intro⟩, step398092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242797 : Forces 13 101 12 [3,1,0,7,5,0,11,10,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step338513
  decide +kernel

theorem step242798 : Forces 13 101 12 [3,1,0,7,5,0,0,10,11,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step158970 : Forces 13 101 11 [3,1,0,7,5,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step242794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242795⟩, True.intro⟩, True.intro⟩, step242796⟩, step242797⟩, True.intro⟩, step242798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158971 : Forces 13 101 11 [3,1,0,7,5,0,0,0,10,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step94695 : Forces 13 101 10 [3,1,0,7,5,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step158966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158967⟩, True.intro⟩, True.intro⟩, step158968⟩, step158969⟩, step158970⟩, step158971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46172 : Forces 13 101 9 [3,1,0,7,5,0,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step94689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94690⟩, True.intro⟩, True.intro⟩, step94691⟩, step94692⟩, step94693⟩, step94694⟩, step94695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20285 : Forces 13 101 8 [3,1,0,7,5,0,0,0,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46172
  decide +kernel

end Pure13L101
