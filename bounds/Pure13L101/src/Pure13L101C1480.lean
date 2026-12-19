import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40810 : Forces 13 101 9 [1,4,0,0,0,6,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step40811 : Forces 13 101 9 [1,4,8,0,0,6,7,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step84791 : Forces 13 101 10 [1,4,0,8,0,6,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step84792 : Forces 13 101 10 [1,4,9,8,0,6,7,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step145951 : Forces 13 101 11 [1,4,0,8,9,6,7,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145952 : Forces 13 101 11 [1,4,10,8,9,6,7,0,0,3,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step145953 : Forces 13 101 11 [1,4,0,8,9,6,7,10,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step145954 : Forces 13 101 11 [1,4,0,8,9,6,7,0,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step145955 : Forces 13 101 11 [1,4,0,8,9,6,7,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84793 : Forces 13 101 10 [1,4,0,8,9,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145953⟩, step145954⟩, True.intro⟩, step145955⟩, True.intro⟩
  decide +kernel

theorem step145956 : Forces 13 101 11 [1,4,0,8,0,6,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145957 : Forces 13 101 11 [1,4,10,8,0,6,7,9,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step145958 : Forces 13 101 11 [1,4,0,8,10,6,7,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step145959 : Forces 13 101 11 [1,4,0,8,0,6,7,9,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step145960 : Forces 13 101 11 [1,4,0,8,0,6,7,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step84794 : Forces 13 101 10 [1,4,0,8,0,6,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145957⟩, True.intro⟩, step145958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145959⟩, True.intro⟩, step145960⟩, True.intro⟩
  decide +kernel

theorem step84795 : Forces 13 101 10 [1,4,0,8,0,6,7,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step145961 : Forces 13 101 11 [1,4,0,8,0,6,7,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step145962 : Forces 13 101 11 [1,4,10,8,0,6,7,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step145963 : Forces 13 101 11 [1,4,0,8,10,6,7,0,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x54842018c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step440988 : Forces 13 101 16 [1,4,0,8,0,6,7,10,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step440989 : Forces 13 101 16 [1,4,15,8,0,6,7,10,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step440990 : Forces 13 101 16 [1,4,0,8,15,6,7,10,0,3,9,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step448098 : Forces 13 101 17 [1,4,0,8,0,6,7,10,15,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step448099 : Forces 13 101 17 [1,4,16,8,0,6,7,10,15,3,9,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step448100 : Forces 13 101 17 [1,4,0,8,16,6,7,10,15,3,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step440991 : Forces 13 101 16 [1,4,0,8,0,6,7,10,15,3,9,2] [] Required := by
  refine splitGap ?_ step448098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448099⟩, True.intro⟩, step448100⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423824 : Forces 13 101 15 [1,4,0,8,0,6,7,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step440988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440989⟩, True.intro⟩, step440990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387102 : Forces 13 101 14 [1,4,0,8,0,6,7,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423824
  decide +kernel

theorem step318083 : Forces 13 101 13 [1,4,0,8,0,6,7,10,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step387102
  decide +kernel

theorem step224681 : Forces 13 101 12 [1,4,0,8,0,6,7,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318083
  decide +kernel

theorem step145964 : Forces 13 101 11 [1,4,0,8,0,6,7,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224681
  decide +kernel

theorem step145965 : Forces 13 101 11 [1,4,0,8,0,6,7,0,10,3,9,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step84796 : Forces 13 101 10 [1,4,0,8,0,6,7,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step145961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145962⟩, True.intro⟩, step145963⟩, True.intro⟩, True.intro⟩, step145964⟩, step145965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40812 : Forces 13 101 9 [1,4,0,8,0,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84792⟩, True.intro⟩, step84793⟩, True.intro⟩, True.intro⟩, step84794⟩, step84795⟩, True.intro⟩, step84796⟩, True.intro⟩
  decide +kernel

theorem step84797 : Forces 13 101 10 [1,4,0,0,8,6,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step84798 : Forces 13 101 10 [1,4,9,0,8,6,7,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step145966 : Forces 13 101 11 [1,4,0,9,8,6,7,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step145967 : Forces 13 101 11 [1,4,10,9,8,6,7,0,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step145968 : Forces 13 101 11 [1,4,0,9,8,6,7,10,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step145969 : Forces 13 101 11 [1,4,0,9,8,6,7,0,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step145970 : Forces 13 101 11 [1,4,0,9,8,6,7,0,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step84799 : Forces 13 101 10 [1,4,0,9,8,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145968⟩, step145969⟩, True.intro⟩, step145970⟩, True.intro⟩
  decide +kernel

theorem step84800 : Forces 13 101 10 [1,4,0,0,8,6,7,9,0,3,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(454,p 0x19316a14948d1c318818c2),(909,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step145971 : Forces 13 101 11 [1,4,0,0,8,6,7,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step145972 : Forces 13 101 11 [1,4,10,0,8,6,7,0,9,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step145973 : Forces 13 101 11 [1,4,0,10,8,6,7,0,9,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step145974 : Forces 13 101 11 [1,4,0,0,8,6,7,10,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145975 : Forces 13 101 11 [1,4,0,0,8,6,7,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84801 : Forces 13 101 10 [1,4,0,0,8,6,7,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step145971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145972⟩, step145973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145974⟩, True.intro⟩, True.intro⟩, step145975⟩, True.intro⟩
  decide +kernel

theorem step84802 : Forces 13 101 10 [1,4,0,0,8,6,7,0,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step40813 : Forces 13 101 9 [1,4,0,0,8,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84798⟩, step84799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84800⟩, step84801⟩, True.intro⟩, step84802⟩, True.intro⟩
  decide +kernel

theorem step84803 : Forces 13 101 10 [1,4,0,0,0,6,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step84804 : Forces 13 101 10 [1,4,9,0,0,6,7,8,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step145976 : Forces 13 101 11 [1,4,0,9,0,6,7,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145977 : Forces 13 101 11 [1,4,10,9,0,6,7,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step224682 : Forces 13 101 12 [1,4,0,9,10,6,7,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224683 : Forces 13 101 12 [1,4,11,9,10,6,7,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step224684 : Forces 13 101 12 [1,4,0,9,10,6,7,8,11,3,0,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step224685 : Forces 13 101 12 [1,4,0,9,10,6,7,8,0,3,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step145978 : Forces 13 101 11 [1,4,0,9,10,6,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224684⟩, True.intro⟩, step224685⟩, True.intro⟩
  decide +kernel

theorem step145979 : Forces 13 101 11 [1,4,0,9,0,6,7,8,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step145980 : Forces 13 101 11 [1,4,0,9,0,6,7,8,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step84805 : Forces 13 101 10 [1,4,0,9,0,6,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145977⟩, True.intro⟩, step145978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145979⟩, True.intro⟩, step145980⟩, True.intro⟩
  decide +kernel

theorem step84806 : Forces 13 101 10 [1,4,0,0,9,6,7,8,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step84807 : Forces 13 101 10 [1,4,0,0,0,6,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step84808 : Forces 13 101 10 [1,4,0,0,0,6,7,8,0,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step40814 : Forces 13 101 9 [1,4,0,0,0,6,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84804⟩, step84805⟩, step84806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84807⟩, True.intro⟩, step84808⟩, True.intro⟩
  decide +kernel

theorem step84809 : Forces 13 101 10 [1,4,0,0,0,6,7,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step84810 : Forces 13 101 10 [1,4,9,0,0,6,7,0,8,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step84811 : Forces 13 101 10 [1,4,0,9,0,6,7,0,8,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step145981 : Forces 13 101 11 [1,4,0,0,9,6,7,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step145982 : Forces 13 101 11 [1,4,10,0,9,6,7,0,8,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step145983 : Forces 13 101 11 [1,4,0,10,9,6,7,0,8,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step145984 : Forces 13 101 11 [1,4,0,0,9,6,7,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step145985 : Forces 13 101 11 [1,4,0,0,9,6,7,0,8,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84812 : Forces 13 101 10 [1,4,0,0,9,6,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step145981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145982⟩, step145983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145984⟩, True.intro⟩, True.intro⟩, step145985⟩, True.intro⟩
  decide +kernel

theorem step84813 : Forces 13 101 10 [1,4,0,0,0,6,7,9,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step84814 : Forces 13 101 10 [1,4,0,0,0,6,7,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40815 : Forces 13 101 9 [1,4,0,0,0,6,7,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step84809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84810⟩, step84811⟩, step84812⟩, True.intro⟩, True.intro⟩, step84813⟩, True.intro⟩, True.intro⟩, step84814⟩, True.intro⟩
  decide +kernel

theorem step40816 : Forces 13 101 9 [1,4,0,0,0,6,7,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step18390 : Forces 13 101 8 [1,4,0,0,0,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40811⟩, step40812⟩, step40813⟩, True.intro⟩, True.intro⟩, step40814⟩, step40815⟩, True.intro⟩, step40816⟩, True.intro⟩
  decide +kernel

theorem step40817 : Forces 13 101 9 [1,4,0,0,0,6,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step84815 : Forces 13 101 10 [1,4,8,0,0,6,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step84816 : Forces 13 101 10 [1,4,8,9,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step145986 : Forces 13 101 11 [1,4,8,0,9,6,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step145987 : Forces 13 101 11 [1,4,8,10,9,6,0,7,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step224686 : Forces 13 101 12 [1,4,8,0,9,6,10,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224687 : Forces 13 101 12 [1,4,8,11,9,6,10,7,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step224688 : Forces 13 101 12 [1,4,8,0,9,6,10,7,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step224689 : Forces 13 101 12 [1,4,8,0,9,6,10,7,0,3,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step145988 : Forces 13 101 11 [1,4,8,0,9,6,10,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224688⟩, True.intro⟩, step224689⟩, True.intro⟩
  decide +kernel

theorem step145989 : Forces 13 101 11 [1,4,8,0,9,6,0,7,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step145990 : Forces 13 101 11 [1,4,8,0,9,6,0,7,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step84817 : Forces 13 101 10 [1,4,8,0,9,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145987⟩, True.intro⟩, True.intro⟩, step145988⟩, True.intro⟩, step145989⟩, True.intro⟩, step145990⟩, True.intro⟩
  decide +kernel

theorem step84818 : Forces 13 101 10 [1,4,8,0,0,6,9,7,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step84819 : Forces 13 101 10 [1,4,8,0,0,6,0,7,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step84820 : Forces 13 101 10 [1,4,8,0,0,6,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step40818 : Forces 13 101 9 [1,4,8,0,0,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84816⟩, step84817⟩, True.intro⟩, step84818⟩, True.intro⟩, step84819⟩, True.intro⟩, step84820⟩, True.intro⟩
  decide +kernel

theorem step84821 : Forces 13 101 10 [1,4,0,8,0,6,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84822 : Forces 13 101 10 [1,4,9,8,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step145991 : Forces 13 101 11 [1,4,0,8,9,6,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step145992 : Forces 13 101 11 [1,4,10,8,9,6,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step145993 : Forces 13 101 11 [1,4,0,8,9,6,10,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step145994 : Forces 13 101 11 [1,4,0,8,9,6,0,7,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step145995 : Forces 13 101 11 [1,4,0,8,9,6,0,7,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84823 : Forces 13 101 10 [1,4,0,8,9,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145993⟩, True.intro⟩, step145994⟩, True.intro⟩, step145995⟩, True.intro⟩
  decide +kernel

theorem step145996 : Forces 13 101 11 [1,4,0,8,0,6,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step145997 : Forces 13 101 11 [1,4,10,8,0,6,9,7,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step145998 : Forces 13 101 11 [1,4,0,8,10,6,9,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step145999 : Forces 13 101 11 [1,4,0,8,0,6,9,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146000 : Forces 13 101 11 [1,4,0,8,0,6,9,7,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84824 : Forces 13 101 10 [1,4,0,8,0,6,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step145996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step145997⟩, True.intro⟩, step145998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145999⟩, True.intro⟩, step146000⟩, True.intro⟩
  decide +kernel

theorem step84825 : Forces 13 101 10 [1,4,0,8,0,6,0,7,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146001 : Forces 13 101 11 [1,4,0,8,0,6,0,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146002 : Forces 13 101 11 [1,4,10,8,0,6,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387103 : Forces 13 101 14 [1,4,0,8,10,6,0,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387104 : Forces 13 101 14 [1,4,13,8,10,6,0,7,0,3,9,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step440992 : Forces 13 101 16 [1,4,0,8,10,6,13,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440993 : Forces 13 101 16 [1,4,15,8,10,6,13,7,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step440994 : Forces 13 101 16 [1,4,0,8,10,6,13,7,15,3,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step423825 : Forces 13 101 15 [1,4,0,8,10,6,13,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step440992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387105 : Forces 13 101 14 [1,4,0,8,10,6,13,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423825
  decide +kernel

theorem step387106 : Forces 13 101 14 [1,4,0,8,10,6,0,7,13,3,9,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step318084 : Forces 13 101 13 [1,4,0,8,10,6,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step387103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387105⟩, True.intro⟩, step387106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224690 : Forces 13 101 12 [1,4,0,8,10,6,0,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318084
  decide +kernel

theorem step146003 : Forces 13 101 11 [1,4,0,8,10,6,0,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224690
  decide +kernel

theorem step387107 : Forces 13 101 14 [1,4,0,8,0,6,10,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387108 : Forces 13 101 14 [1,4,13,8,0,6,10,7,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step440995 : Forces 13 101 16 [1,4,0,8,13,6,10,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440996 : Forces 13 101 16 [1,4,15,8,13,6,10,7,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step440997 : Forces 13 101 16 [1,4,0,8,13,6,10,7,15,3,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step423826 : Forces 13 101 15 [1,4,0,8,13,6,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step440995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387109 : Forces 13 101 14 [1,4,0,8,13,6,10,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423826
  decide +kernel

theorem step387110 : Forces 13 101 14 [1,4,0,8,0,6,10,7,13,3,9,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step318085 : Forces 13 101 13 [1,4,0,8,0,6,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step387107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387108⟩, True.intro⟩, step387109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224691 : Forces 13 101 12 [1,4,0,8,0,6,10,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318085
  decide +kernel

theorem step146004 : Forces 13 101 11 [1,4,0,8,0,6,10,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224691
  decide +kernel

theorem step146005 : Forces 13 101 11 [1,4,0,8,0,6,0,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step84826 : Forces 13 101 10 [1,4,0,8,0,6,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step146001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146002⟩, True.intro⟩, step146003⟩, True.intro⟩, step146004⟩, True.intro⟩, step146005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40819 : Forces 13 101 9 [1,4,0,8,0,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84822⟩, True.intro⟩, step84823⟩, True.intro⟩, step84824⟩, True.intro⟩, step84825⟩, True.intro⟩, step84826⟩, True.intro⟩
  decide +kernel

theorem step84827 : Forces 13 101 10 [1,4,0,0,8,6,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step84828 : Forces 13 101 10 [1,4,9,0,8,6,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step146006 : Forces 13 101 11 [1,4,0,9,8,6,0,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146007 : Forces 13 101 11 [1,4,10,9,8,6,0,7,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step146008 : Forces 13 101 11 [1,4,0,9,8,6,10,7,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step146009 : Forces 13 101 11 [1,4,0,9,8,6,0,7,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step224692 : Forces 13 101 12 [1,4,0,9,8,6,0,7,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step224693 : Forces 13 101 12 [1,4,11,9,8,6,0,7,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step224694 : Forces 13 101 12 [1,4,0,9,8,6,11,7,0,3,10,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step224695 : Forces 13 101 12 [1,4,0,9,8,6,0,7,11,3,10,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step146010 : Forces 13 101 11 [1,4,0,9,8,6,0,7,0,3,10,2] [] Required := by
  refine splitGap ?_ step224692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224694⟩, True.intro⟩, step224695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84829 : Forces 13 101 10 [1,4,0,9,8,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146008⟩, True.intro⟩, step146009⟩, True.intro⟩, step146010⟩, True.intro⟩
  decide +kernel

theorem step146011 : Forces 13 101 11 [1,4,0,0,8,6,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146012 : Forces 13 101 11 [1,4,10,0,8,6,9,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step224696 : Forces 13 101 12 [1,4,0,10,8,6,9,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224697 : Forces 13 101 12 [1,4,11,10,8,6,9,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step224698 : Forces 13 101 12 [1,4,0,10,8,6,9,7,11,3,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step224699 : Forces 13 101 12 [1,4,0,10,8,6,9,7,0,3,11,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step146013 : Forces 13 101 11 [1,4,0,10,8,6,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224698⟩, True.intro⟩, step224699⟩, True.intro⟩
  decide +kernel

theorem step146014 : Forces 13 101 11 [1,4,0,0,8,6,9,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step146015 : Forces 13 101 11 [1,4,0,0,8,6,9,7,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84830 : Forces 13 101 10 [1,4,0,0,8,6,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146012⟩, step146013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146014⟩, True.intro⟩, step146015⟩, True.intro⟩
  decide +kernel

theorem step84831 : Forces 13 101 10 [1,4,0,0,8,6,0,7,9,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step84832 : Forces 13 101 10 [1,4,0,0,8,6,0,7,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step40820 : Forces 13 101 9 [1,4,0,0,8,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84828⟩, step84829⟩, True.intro⟩, True.intro⟩, step84830⟩, True.intro⟩, step84831⟩, True.intro⟩, step84832⟩, True.intro⟩
  decide +kernel

theorem step84833 : Forces 13 101 10 [1,4,0,0,0,6,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step84834 : Forces 13 101 10 [1,4,9,0,0,6,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step146016 : Forces 13 101 11 [1,4,0,9,0,6,8,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146017 : Forces 13 101 11 [1,4,10,9,0,6,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step224700 : Forces 13 101 12 [1,4,0,9,10,6,8,7,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224701 : Forces 13 101 12 [1,4,11,9,10,6,8,7,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step224702 : Forces 13 101 12 [1,4,0,9,10,6,8,7,11,3,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step224703 : Forces 13 101 12 [1,4,0,9,10,6,8,7,0,3,11,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step146018 : Forces 13 101 11 [1,4,0,9,10,6,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step224700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224702⟩, True.intro⟩, step224703⟩, True.intro⟩
  decide +kernel

theorem step146019 : Forces 13 101 11 [1,4,0,9,0,6,8,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146020 : Forces 13 101 11 [1,4,0,9,0,6,8,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step84835 : Forces 13 101 10 [1,4,0,9,0,6,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step146016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146017⟩, True.intro⟩, step146018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146019⟩, True.intro⟩, step146020⟩, True.intro⟩
  decide +kernel

theorem step84836 : Forces 13 101 10 [1,4,0,0,9,6,8,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step84837 : Forces 13 101 10 [1,4,0,0,0,6,8,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step84838 : Forces 13 101 10 [1,4,0,0,0,6,8,7,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step40821 : Forces 13 101 9 [1,4,0,0,0,6,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step84833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84834⟩, step84835⟩, step84836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84837⟩, True.intro⟩, step84838⟩, True.intro⟩
  decide +kernel

theorem step40822 : Forces 13 101 9 [1,4,0,0,0,6,0,7,8,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d231682a51cc44f34518828c2),(681,p 0x64c5a862d231682a41cc3cd2c418820c2),(228,p 0x64c5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step84839 : Forces 13 101 10 [1,4,0,0,0,6,0,7,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step84840 : Forces 13 101 10 [1,4,9,0,0,6,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step318086 : Forces 13 101 13 [1,4,0,9,0,6,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318087 : Forces 13 101 13 [1,4,12,9,0,6,0,7,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step423827 : Forces 13 101 15 [1,4,0,9,12,6,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423828 : Forces 13 101 15 [1,4,14,9,12,6,0,7,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step423829 : Forces 13 101 15 [1,4,0,9,12,6,14,7,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step423830 : Forces 13 101 15 [1,4,0,9,12,6,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step387111 : Forces 13 101 14 [1,4,0,9,12,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423829⟩, True.intro⟩, step423830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318088 : Forces 13 101 13 [1,4,0,9,12,6,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387111
  decide +kernel

theorem step423831 : Forces 13 101 15 [1,4,0,9,0,6,12,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423832 : Forces 13 101 15 [1,4,14,9,0,6,12,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step440998 : Forces 13 101 16 [1,4,0,9,14,6,12,7,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440999 : Forces 13 101 16 [1,4,15,9,14,6,12,7,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441000 : Forces 13 101 16 [1,4,0,9,14,6,12,7,15,3,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step423833 : Forces 13 101 15 [1,4,0,9,14,6,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step440998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423834 : Forces 13 101 15 [1,4,0,9,0,6,12,7,14,3,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step387112 : Forces 13 101 14 [1,4,0,9,0,6,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423832⟩, True.intro⟩, step423833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318089 : Forces 13 101 13 [1,4,0,9,0,6,12,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387112
  decide +kernel

theorem step318090 : Forces 13 101 13 [1,4,0,9,0,6,0,7,12,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e62239482c518820c2),(588,p 0x1120e61e314824418820c2),(589,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step224704 : Forces 13 101 12 [1,4,0,9,0,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318087⟩, True.intro⟩, step318088⟩, True.intro⟩, step318089⟩, True.intro⟩, step318090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146021 : Forces 13 101 11 [1,4,0,9,0,6,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224704
  decide +kernel

theorem step84841 : Forces 13 101 10 [1,4,0,9,0,6,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146021
  decide +kernel

theorem step318091 : Forces 13 101 13 [1,4,0,0,9,6,0,7,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step318092 : Forces 13 101 13 [1,4,12,0,9,6,0,7,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step423835 : Forces 13 101 15 [1,4,0,12,9,6,0,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step448101 : Forces 13 101 17 [1,4,14,12,9,6,0,7,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step448102 : Forces 13 101 17 [1,4,14,12,9,6,16,7,0,3,8,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step448103 : Forces 13 101 17 [1,4,14,12,9,6,0,7,16,3,8,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step441001 : Forces 13 101 16 [1,4,14,12,9,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step448101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448102⟩, True.intro⟩, step448103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423836 : Forces 13 101 15 [1,4,14,12,9,6,0,7,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step441001
  decide +kernel

theorem step423837 : Forces 13 101 15 [1,4,0,12,9,6,14,7,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step423838 : Forces 13 101 15 [1,4,0,12,9,6,0,7,14,3,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step387113 : Forces 13 101 14 [1,4,0,12,9,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423837⟩, True.intro⟩, step423838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318093 : Forces 13 101 13 [1,4,0,12,9,6,0,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387113
  decide +kernel

theorem step423839 : Forces 13 101 15 [1,4,0,0,9,6,12,7,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step423840 : Forces 13 101 15 [1,4,14,0,9,6,12,7,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step448104 : Forces 13 101 17 [1,4,0,14,9,6,12,7,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448105 : Forces 13 101 17 [1,4,16,14,9,6,12,7,0,3,8,2] [] Required := by
  refine collision 1 4 4 8 34 ?_
  decide +kernel

theorem step448106 : Forces 13 101 17 [1,4,0,14,9,6,12,7,16,3,8,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step441002 : Forces 13 101 16 [1,4,0,14,9,6,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step448104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423841 : Forces 13 101 15 [1,4,0,14,9,6,12,7,0,3,8,2] [] Required := by
  refine advance 4 6 ?_ step441002
  decide +kernel

theorem step423842 : Forces 13 101 15 [1,4,0,0,9,6,12,7,14,3,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step387114 : Forces 13 101 14 [1,4,0,0,9,6,12,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step423839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423840⟩, step423841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318094 : Forces 13 101 13 [1,4,0,0,9,6,12,7,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387114
  decide +kernel

theorem step318095 : Forces 13 101 13 [1,4,0,0,9,6,0,7,12,3,8,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step224705 : Forces 13 101 12 [1,4,0,0,9,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step318091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318092⟩, step318093⟩, True.intro⟩, True.intro⟩, step318094⟩, True.intro⟩, step318095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146022 : Forces 13 101 11 [1,4,0,0,9,6,0,7,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224705
  decide +kernel

theorem step84842 : Forces 13 101 10 [1,4,0,0,9,6,0,7,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146022
  decide +kernel

theorem step84843 : Forces 13 101 10 [1,4,0,0,0,6,9,7,0,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step84844 : Forces 13 101 10 [1,4,0,0,0,6,0,7,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40823 : Forces 13 101 9 [1,4,0,0,0,6,0,7,0,3,8,2] [] Required := by
  refine splitGap ?_ step84839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84840⟩, step84841⟩, step84842⟩, True.intro⟩, step84843⟩, True.intro⟩, step84844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18391 : Forces 13 101 8 [1,4,0,0,0,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step40817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40818⟩, step40819⟩, step40820⟩, True.intro⟩, step40821⟩, True.intro⟩, step40822⟩, True.intro⟩, step40823⟩, True.intro⟩
  decide +kernel

theorem step40824 : Forces 13 101 9 [1,4,0,0,0,6,0,0,7,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40825 : Forces 13 101 9 [1,4,8,0,0,6,0,0,7,3,0,2] [] Required := by
  refine priced 10000 [(337,p 0x64c5a862d265528e62278c41862083102),(112,p 0x64c5a862d255520e61e68a41842082102),(506,p 0x64c5a862d255320e61e68a41842082102),(112,p 0x64c5a862d255320e61e58841842082102),(731,p 0x3262d44cf1ce61a2108)] ?_
  decide +kernel

theorem step40826 : Forces 13 101 9 [1,4,0,8,0,6,0,0,7,3,0,2] [] Required := by
  refine priced 10001 [(313,p 0x64c5a862d265528e622394834518828c2),(312,p 0x64c5a862d255320e61e394824418820c2),(625,p 0x64c5a862d255120e61e314824418820c2),(312,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step84845 : Forces 13 101 10 [1,4,0,0,8,6,0,0,7,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step84846 : Forces 13 101 10 [1,4,9,0,8,6,0,0,7,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step84847 : Forces 13 101 10 [1,4,0,9,8,6,0,0,7,3,0,2] [] Required := by
  refine priced 10000 [(488,p 0x3262d4316932a94730839439c834618830c2),(244,p 0x3262d431692a990730739439c82c418820c2),(609,p 0x19316a18b49544739839ca24318818c2),(244,p 0x64c5a889e39cc)] ?_
  decide +kernel

theorem step224706 : Forces 13 101 12 [1,4,0,0,8,6,9,0,7,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step224707 : Forces 13 101 12 [1,4,11,0,8,6,9,0,7,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224708 : Forces 13 101 12 [1,4,0,11,8,6,9,0,7,3,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b50c5a4c94838a418420a34618830c2),(2,p 0x3262d431692a420e24318818c2)] ?_
  decide +kernel

theorem step224709 : Forces 13 101 12 [1,4,0,0,8,6,9,11,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step224710 : Forces 13 101 12 [1,4,0,0,8,6,9,0,7,3,11,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step146023 : Forces 13 101 11 [1,4,0,0,8,6,9,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step224706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224707⟩, step224708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224709⟩, True.intro⟩, True.intro⟩, step224710⟩, True.intro⟩
  decide +kernel

theorem step84848 : Forces 13 101 10 [1,4,0,0,8,6,9,0,7,3,0,2] [] Required := by
  refine advance 8 10 ?_ step146023
  decide +kernel

theorem step84849 : Forces 13 101 10 [1,4,0,0,8,6,0,9,7,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d4316918b41528e610728f34518828c2),(238,p 0xc98b50c5a488e730d1c318818c2),(358,p 0x64c5a888e730b1c318818c2),(357,p 0x19316a0e738b1c318818c2)] ?_
  decide +kernel

theorem step84850 : Forces 13 101 10 [1,4,0,0,8,6,0,0,7,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step40827 : Forces 13 101 9 [1,4,0,0,8,6,0,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step84845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84846⟩, step84847⟩, True.intro⟩, True.intro⟩, step84848⟩, step84849⟩, True.intro⟩, True.intro⟩, step84850⟩, True.intro⟩
  decide +kernel

theorem step84851 : Forces 13 101 10 [1,4,0,0,0,6,8,0,7,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step84852 : Forces 13 101 10 [1,4,9,0,0,6,8,0,7,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step84853 : Forces 13 101 10 [1,4,0,9,0,6,8,0,7,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step224711 : Forces 13 101 12 [1,4,0,0,9,6,8,0,7,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step224712 : Forces 13 101 12 [1,4,11,0,9,6,8,0,7,3,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step224713 : Forces 13 101 12 [1,4,0,11,9,6,8,0,7,3,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step224714 : Forces 13 101 12 [1,4,0,0,9,6,8,11,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step224715 : Forces 13 101 12 [1,4,0,0,9,6,8,0,7,3,11,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step146024 : Forces 13 101 11 [1,4,0,0,9,6,8,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step224711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224712⟩, step224713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224714⟩, True.intro⟩, True.intro⟩, step224715⟩, True.intro⟩
  decide +kernel

theorem step84854 : Forces 13 101 10 [1,4,0,0,9,6,8,0,7,3,0,2] [] Required := by
  refine advance 8 10 ?_ step146024
  decide +kernel

theorem step84855 : Forces 13 101 10 [1,4,0,0,0,6,8,9,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step84856 : Forces 13 101 10 [1,4,0,0,0,6,8,0,7,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step40828 : Forces 13 101 9 [1,4,0,0,0,6,8,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step84851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84852⟩, step84853⟩, step84854⟩, True.intro⟩, True.intro⟩, step84855⟩, True.intro⟩, True.intro⟩, step84856⟩, True.intro⟩
  decide +kernel

theorem step40829 : Forces 13 101 9 [1,4,0,0,0,6,0,8,7,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d231682a51cc44f34518828c2),(681,p 0x64c5a862d231682a41cc3cd2c418820c2),(228,p 0x64c5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step40830 : Forces 13 101 9 [1,4,0,0,0,6,0,0,7,3,8,2] [] Required := by
  refine collision 8 10 10 12 10 ?_
  decide +kernel

theorem step18392 : Forces 13 101 8 [1,4,0,0,0,6,0,0,7,3,0,2] [] Required := by
  refine splitGap ?_ step40824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40825⟩, step40826⟩, step40827⟩, True.intro⟩, step40828⟩, step40829⟩, True.intro⟩, True.intro⟩, step40830⟩, True.intro⟩
  decide +kernel

end Pure13L101
