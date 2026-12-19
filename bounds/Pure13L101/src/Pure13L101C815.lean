import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31981 : Forces 13 101 9 [1,3,7,0,5,0,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step31982 : Forces 13 101 9 [1,3,7,8,5,0,6,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step31983 : Forces 13 101 9 [1,3,7,0,5,8,6,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x659659290714830941478e41872083902),(3,p 0x32aa64210)] ?_
  decide +kernel

theorem step67955 : Forces 13 101 10 [1,3,7,0,5,0,6,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step67956 : Forces 13 101 10 [1,3,7,9,5,0,6,8,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step67957 : Forces 13 101 10 [1,3,7,0,5,9,6,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step67958 : Forces 13 101 10 [1,3,7,0,5,0,6,8,9,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step287820 : Forces 13 101 13 [1,3,7,0,5,0,6,8,0,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step287821 : Forces 13 101 13 [1,3,7,12,5,0,6,8,0,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step367883 : Forces 13 101 14 [1,3,7,0,5,12,6,8,0,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step367884 : Forces 13 101 14 [1,3,7,13,5,12,6,8,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step367885 : Forces 13 101 14 [1,3,7,0,5,12,6,8,13,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a468a41852082902),(3,p 0x5ad6)] ?_
  decide +kernel

theorem step367886 : Forces 13 101 14 [1,3,7,0,5,12,6,8,0,9,13,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step287822 : Forces 13 101 13 [1,3,7,0,5,12,6,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step367883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367885⟩, True.intro⟩, step367886⟩, True.intro⟩
  decide +kernel

theorem step287823 : Forces 13 101 13 [1,3,7,0,5,0,6,8,12,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d24c831468a41852082902),(1,p 0xc5ac318c)] ?_
  decide +kernel

theorem step287824 : Forces 13 101 13 [1,3,7,0,5,0,6,8,0,9,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step198052 : Forces 13 101 12 [1,3,7,0,5,0,6,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step287820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287821⟩, True.intro⟩, step287822⟩, True.intro⟩, True.intro⟩, step287823⟩, True.intro⟩, step287824⟩, True.intro⟩
  decide +kernel

theorem step124213 : Forces 13 101 11 [1,3,7,0,5,0,6,8,0,9,0,2] [] Required := by
  refine advance 0 3 ?_ step198052
  decide +kernel

theorem step67959 : Forces 13 101 10 [1,3,7,0,5,0,6,8,0,9,0,2] [] Required := by
  refine advance 1 3 ?_ step124213
  decide +kernel

theorem step67960 : Forces 13 101 10 [1,3,7,0,5,0,6,8,0,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step31984 : Forces 13 101 9 [1,3,7,0,5,0,6,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step67955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67956⟩, True.intro⟩, step67957⟩, True.intro⟩, True.intro⟩, step67958⟩, step67959⟩, step67960⟩, True.intro⟩
  decide +kernel

theorem step67961 : Forces 13 101 10 [1,3,7,0,5,0,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step67962 : Forces 13 101 10 [1,3,7,9,5,0,6,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step67963 : Forces 13 101 10 [1,3,7,0,5,9,6,0,8,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x32c98a495290712830841478c41852082902),(2,p 0x64a5284210)] ?_
  decide +kernel

theorem step67964 : Forces 13 101 10 [1,3,7,0,5,0,6,9,8,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c831468a41852082902),(1,p 0xc94a5063182108),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step287825 : Forces 13 101 13 [1,3,7,0,5,0,6,0,8,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step287826 : Forces 13 101 13 [1,3,7,12,5,0,6,0,8,9,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step287827 : Forces 13 101 13 [1,3,7,0,5,12,6,0,8,9,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step367887 : Forces 13 101 14 [1,3,7,0,5,0,6,12,8,9,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step367888 : Forces 13 101 14 [1,3,7,13,5,0,6,12,8,9,0,2] [] Required := by
  refine collision 0 5 7 10 29 ?_
  decide +kernel

theorem step367889 : Forces 13 101 14 [1,3,7,0,5,13,6,12,8,9,0,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step413589 : Forces 13 101 15 [1,3,7,0,5,0,6,12,8,9,13,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step413590 : Forces 13 101 15 [1,3,7,14,5,0,6,12,8,9,13,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step413591 : Forces 13 101 15 [1,3,7,0,5,14,6,12,8,9,13,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step367890 : Forces 13 101 14 [1,3,7,0,5,0,6,12,8,9,13,2] [] Required := by
  refine splitGap ?_ step413589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413590⟩, True.intro⟩, step413591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287828 : Forces 13 101 13 [1,3,7,0,5,0,6,12,8,9,0,2] [] Required := by
  refine splitGap ?_ step367887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367888⟩, True.intro⟩, step367889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367890⟩, True.intro⟩
  decide +kernel

theorem step367891 : Forces 13 101 14 [1,3,7,0,5,0,6,0,8,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step367892 : Forces 13 101 14 [1,3,7,13,5,0,6,0,8,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step436195 : Forces 13 101 16 [1,3,7,0,5,13,6,0,8,9,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436196 : Forces 13 101 16 [1,3,7,15,5,13,6,0,8,9,12,2] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step436197 : Forces 13 101 16 [1,3,7,0,5,13,6,15,8,9,12,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step413592 : Forces 13 101 15 [1,3,7,0,5,13,6,0,8,9,12,2] [] Required := by
  refine splitGap ?_ step436195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436196⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367893 : Forces 13 101 14 [1,3,7,0,5,13,6,0,8,9,12,2] [] Required := by
  refine advance 10 12 ?_ step413592
  decide +kernel

theorem step367894 : Forces 13 101 14 [1,3,7,0,5,0,6,13,8,9,12,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step287829 : Forces 13 101 13 [1,3,7,0,5,0,6,0,8,9,12,2] [] Required := by
  refine splitGap ?_ step367891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367892⟩, True.intro⟩, step367893⟩, True.intro⟩, step367894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198053 : Forces 13 101 12 [1,3,7,0,5,0,6,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step287825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287826⟩, True.intro⟩, step287827⟩, True.intro⟩, step287828⟩, True.intro⟩, True.intro⟩, step287829⟩, True.intro⟩
  decide +kernel

theorem step124214 : Forces 13 101 11 [1,3,7,0,5,0,6,0,8,9,0,2] [] Required := by
  refine advance 0 3 ?_ step198053
  decide +kernel

theorem step67965 : Forces 13 101 10 [1,3,7,0,5,0,6,0,8,9,0,2] [] Required := by
  refine advance 1 3 ?_ step124214
  decide +kernel

theorem step67966 : Forces 13 101 10 [1,3,7,0,5,0,6,0,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step31985 : Forces 13 101 9 [1,3,7,0,5,0,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67962⟩, True.intro⟩, step67963⟩, True.intro⟩, step67964⟩, True.intro⟩, step67965⟩, step67966⟩, True.intro⟩
  decide +kernel

theorem step67967 : Forces 13 101 10 [1,3,7,0,5,0,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step67968 : Forces 13 101 10 [1,3,7,9,5,0,6,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step67969 : Forces 13 101 10 [1,3,7,0,5,9,6,0,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d4655290712830841478c41852082902),(1,p 0x3262d4655250710830841468a41852082902),(4,p 0x316b264210)] ?_
  decide +kernel

theorem step287830 : Forces 13 101 13 [1,3,7,0,5,0,6,9,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step287831 : Forces 13 101 13 [1,3,7,12,5,0,6,9,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step367895 : Forces 13 101 14 [1,3,7,0,5,12,6,9,0,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step367896 : Forces 13 101 14 [1,3,7,13,5,12,6,9,0,8,0,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step413593 : Forces 13 101 15 [1,3,7,0,5,12,6,9,13,8,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step413594 : Forces 13 101 15 [1,3,7,14,5,12,6,9,13,8,0,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step413595 : Forces 13 101 15 [1,3,7,0,5,12,6,9,13,8,14,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step367897 : Forces 13 101 14 [1,3,7,0,5,12,6,9,13,8,0,2] [] Required := by
  refine splitGap ?_ step413593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413595⟩, True.intro⟩
  decide +kernel

theorem step367898 : Forces 13 101 14 [1,3,7,0,5,12,6,9,0,8,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step287832 : Forces 13 101 13 [1,3,7,0,5,12,6,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step367895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367897⟩, True.intro⟩, step367898⟩, True.intro⟩
  decide +kernel

theorem step367899 : Forces 13 101 14 [1,3,7,0,5,0,6,9,12,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step367900 : Forces 13 101 14 [1,3,7,13,5,0,6,9,12,8,0,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step413596 : Forces 13 101 15 [1,3,7,0,5,13,6,9,12,8,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step413597 : Forces 13 101 15 [1,3,7,14,5,13,6,9,12,8,0,2] [] Required := by
  refine collision 1 5 7 10 29 ?_
  decide +kernel

theorem step413598 : Forces 13 101 15 [1,3,7,0,5,13,6,9,12,8,14,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step367901 : Forces 13 101 14 [1,3,7,0,5,13,6,9,12,8,0,2] [] Required := by
  refine splitGap ?_ step413596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413598⟩, True.intro⟩
  decide +kernel

theorem step367902 : Forces 13 101 14 [1,3,7,0,5,0,6,9,12,8,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step287833 : Forces 13 101 13 [1,3,7,0,5,0,6,9,12,8,0,2] [] Required := by
  refine splitGap ?_ step367899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367900⟩, True.intro⟩, step367901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367902⟩, True.intro⟩
  decide +kernel

theorem step367903 : Forces 13 101 14 [1,3,7,0,5,0,6,9,0,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step367904 : Forces 13 101 14 [1,3,7,13,5,0,6,9,0,8,12,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step445868 : Forces 13 101 17 [1,3,7,0,5,13,6,9,0,8,12,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445869 : Forces 13 101 17 [1,3,7,16,5,13,6,9,0,8,12,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step445870 : Forces 13 101 17 [1,3,7,0,5,13,6,9,16,8,12,2] [] Required := by
  refine collision 4 7 8 10 24 ?_
  decide +kernel

theorem step436198 : Forces 13 101 16 [1,3,7,0,5,13,6,9,0,8,12,2] [] Required := by
  refine splitGap ?_ step445868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413599 : Forces 13 101 15 [1,3,7,0,5,13,6,9,0,8,12,2] [] Required := by
  refine advance 6 8 ?_ step436198
  decide +kernel

theorem step367905 : Forces 13 101 14 [1,3,7,0,5,13,6,9,0,8,12,2] [] Required := by
  refine advance 10 12 ?_ step413599
  decide +kernel

theorem step367906 : Forces 13 101 14 [1,3,7,0,5,0,6,9,13,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step287834 : Forces 13 101 13 [1,3,7,0,5,0,6,9,0,8,12,2] [] Required := by
  refine splitGap ?_ step367903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367904⟩, True.intro⟩, step367905⟩, True.intro⟩, True.intro⟩, step367906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198054 : Forces 13 101 12 [1,3,7,0,5,0,6,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step287830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287831⟩, True.intro⟩, step287832⟩, True.intro⟩, True.intro⟩, step287833⟩, True.intro⟩, step287834⟩, True.intro⟩
  decide +kernel

theorem step124215 : Forces 13 101 11 [1,3,7,0,5,0,6,9,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step198054
  decide +kernel

theorem step67970 : Forces 13 101 10 [1,3,7,0,5,0,6,9,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step124215
  decide +kernel

theorem step287835 : Forces 13 101 13 [1,3,7,0,5,0,6,0,9,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step287836 : Forces 13 101 13 [1,3,7,12,5,0,6,0,9,8,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step287837 : Forces 13 101 13 [1,3,7,0,5,12,6,0,9,8,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step367907 : Forces 13 101 14 [1,3,7,0,5,0,6,12,9,8,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step367908 : Forces 13 101 14 [1,3,7,13,5,0,6,12,9,8,0,2] [] Required := by
  refine collision 0 5 7 10 29 ?_
  decide +kernel

theorem step367909 : Forces 13 101 14 [1,3,7,0,5,13,6,12,9,8,0,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step367910 : Forces 13 101 14 [1,3,7,0,5,0,6,12,9,8,13,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step287838 : Forces 13 101 13 [1,3,7,0,5,0,6,12,9,8,0,2] [] Required := by
  refine splitGap ?_ step367907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367908⟩, True.intro⟩, step367909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367910⟩, True.intro⟩
  decide +kernel

theorem step367911 : Forces 13 101 14 [1,3,7,0,5,0,6,0,9,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step367912 : Forces 13 101 14 [1,3,7,13,5,0,6,0,9,8,12,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step436199 : Forces 13 101 16 [1,3,7,0,5,13,6,0,9,8,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step436200 : Forces 13 101 16 [1,3,7,15,5,13,6,0,9,8,12,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step436201 : Forces 13 101 16 [1,3,7,0,5,13,6,15,9,8,12,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step413600 : Forces 13 101 15 [1,3,7,0,5,13,6,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step436199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367913 : Forces 13 101 14 [1,3,7,0,5,13,6,0,9,8,12,2] [] Required := by
  refine advance 10 12 ?_ step413600
  decide +kernel

theorem step367914 : Forces 13 101 14 [1,3,7,0,5,0,6,13,9,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step287839 : Forces 13 101 13 [1,3,7,0,5,0,6,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step367911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367912⟩, True.intro⟩, step367913⟩, True.intro⟩, step367914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198055 : Forces 13 101 12 [1,3,7,0,5,0,6,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step287835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step287836⟩, True.intro⟩, step287837⟩, True.intro⟩, step287838⟩, True.intro⟩, True.intro⟩, step287839⟩, True.intro⟩
  decide +kernel

theorem step124216 : Forces 13 101 11 [1,3,7,0,5,0,6,0,9,8,0,2] [] Required := by
  refine advance 0 3 ?_ step198055
  decide +kernel

theorem step67971 : Forces 13 101 10 [1,3,7,0,5,0,6,0,9,8,0,2] [] Required := by
  refine advance 1 3 ?_ step124216
  decide +kernel

theorem step67972 : Forces 13 101 10 [1,3,7,0,5,0,6,0,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step31986 : Forces 13 101 9 [1,3,7,0,5,0,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step67967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67968⟩, True.intro⟩, step67969⟩, True.intro⟩, step67970⟩, step67971⟩, True.intro⟩, step67972⟩, True.intro⟩
  decide +kernel

theorem step31987 : Forces 13 101 9 [1,3,7,0,5,0,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step14404 : Forces 13 101 8 [1,3,7,0,5,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31982⟩, True.intro⟩, step31983⟩, True.intro⟩, step31984⟩, step31985⟩, step31986⟩, step31987⟩, True.intro⟩
  decide +kernel

theorem step31988 : Forces 13 101 9 [1,3,0,7,5,0,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step31989 : Forces 13 101 9 [1,3,8,7,5,0,6,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step31990 : Forces 13 101 9 [1,3,0,7,5,8,6,0,0,0,0,2] [] Required := by
  refine priced 5001 [(64,p 0x65965931071483094144a083c718838c2),(449,p 0x32cb2a928388418420a2c518828c2),(769,p 0x32aa64210),(64,p 0xcaa4a52)] ?_
  decide +kernel

theorem step67973 : Forces 13 101 10 [1,3,0,7,5,0,6,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x6596494a04a4e447314318824418820c2),(1,p 0x1965325281e318a1c318818c2)] ?_
  decide +kernel

theorem step67974 : Forces 13 101 10 [1,3,9,7,5,0,6,8,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67975 : Forces 13 101 10 [1,3,0,7,5,9,6,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step67976 : Forces 13 101 10 [1,3,0,7,5,0,6,8,9,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step67977 : Forces 13 101 10 [1,3,0,7,5,0,6,8,0,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step124217 : Forces 13 101 11 [1,3,0,7,5,0,6,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124218 : Forces 13 101 11 [1,3,10,7,5,0,6,8,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step124219 : Forces 13 101 11 [1,3,0,7,5,10,6,8,0,0,9,2] [] Required := by
  refine priced 10 [(1,p 0x196494a04a4e34518828c2),(4,p 0x2a4a52)] ?_
  decide +kernel

theorem step124220 : Forces 13 101 11 [1,3,0,7,5,0,6,8,10,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step367915 : Forces 13 101 14 [1,3,0,7,5,0,6,8,0,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367916 : Forces 13 101 14 [1,3,13,7,5,0,6,8,0,10,9,2] [] Required := by
  refine priced 8 [(1,p 0x64b4a04a4e4483143988)] ?_
  decide +kernel

theorem step367917 : Forces 13 101 14 [1,3,0,7,5,13,6,8,0,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step367918 : Forces 13 101 14 [1,3,0,7,5,0,6,8,13,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287840 : Forces 13 101 13 [1,3,0,7,5,0,6,8,0,10,9,2] [] Required := by
  refine splitGap ?_ step367915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367916⟩, True.intro⟩, True.intro⟩, step367917⟩, True.intro⟩, True.intro⟩, step367918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198056 : Forces 13 101 12 [1,3,0,7,5,0,6,8,0,10,9,2] [] Required := by
  refine advance 3 5 ?_ step287840
  decide +kernel

theorem step124221 : Forces 13 101 11 [1,3,0,7,5,0,6,8,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198056
  decide +kernel

theorem step67978 : Forces 13 101 10 [1,3,0,7,5,0,6,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step124217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124218⟩, True.intro⟩, True.intro⟩, step124219⟩, True.intro⟩, True.intro⟩, step124220⟩, step124221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31991 : Forces 13 101 9 [1,3,0,7,5,0,6,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step67973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67974⟩, True.intro⟩, True.intro⟩, step67975⟩, True.intro⟩, True.intro⟩, step67976⟩, step67977⟩, step67978⟩, True.intro⟩
  decide +kernel

theorem step67979 : Forces 13 101 10 [1,3,0,7,5,0,6,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67980 : Forces 13 101 10 [1,3,9,7,5,0,6,0,8,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67981 : Forces 13 101 10 [1,3,0,7,5,9,6,0,8,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step67982 : Forces 13 101 10 [1,3,0,7,5,0,6,9,8,0,0,2] [] Required := by
  refine priced 10002 [(124,p 0x32c98a48c520528e4c931449883c618830c2),(839,p 0x32c98a48c520528e4c831439882c518828c2),(93,p 0xcb252923c731431882c518828c2)] ?_
  decide +kernel

theorem step124222 : Forces 13 101 11 [1,3,0,7,5,0,6,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124223 : Forces 13 101 11 [1,3,10,7,5,0,6,0,8,9,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step124224 : Forces 13 101 11 [1,3,0,7,5,10,6,0,8,9,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step124225 : Forces 13 101 11 [1,3,0,7,5,0,6,10,8,9,0,2] [] Required := by
  refine priced 9999 [(667,p 0xc98b50c5a462d04c831439882c518828c2),(666,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124226 : Forces 13 101 11 [1,3,0,7,5,0,6,0,8,9,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67983 : Forces 13 101 10 [1,3,0,7,5,0,6,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step124222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124223⟩, True.intro⟩, True.intro⟩, step124224⟩, True.intro⟩, step124225⟩, True.intro⟩, True.intro⟩, step124226⟩, True.intro⟩
  decide +kernel

theorem step124227 : Forces 13 101 11 [1,3,0,7,5,0,6,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124228 : Forces 13 101 11 [1,3,10,7,5,0,6,0,8,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step124229 : Forces 13 101 11 [1,3,0,7,5,10,6,0,8,0,9,2] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step124230 : Forces 13 101 11 [1,3,0,7,5,0,6,10,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step367919 : Forces 13 101 14 [1,3,0,7,5,0,6,0,8,10,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367920 : Forces 13 101 14 [1,3,13,7,5,0,6,0,8,10,9,2] [] Required := by
  refine collision 0 5 8 12 29 ?_
  decide +kernel

theorem step367921 : Forces 13 101 14 [1,3,0,7,5,13,6,0,8,10,9,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step367922 : Forces 13 101 14 [1,3,0,7,5,0,6,13,8,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step287841 : Forces 13 101 13 [1,3,0,7,5,0,6,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step367919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367920⟩, True.intro⟩, True.intro⟩, step367921⟩, True.intro⟩, step367922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198057 : Forces 13 101 12 [1,3,0,7,5,0,6,0,8,10,9,2] [] Required := by
  refine advance 3 5 ?_ step287841
  decide +kernel

theorem step124231 : Forces 13 101 11 [1,3,0,7,5,0,6,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step198057
  decide +kernel

theorem step67984 : Forces 13 101 10 [1,3,0,7,5,0,6,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step124227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124228⟩, True.intro⟩, True.intro⟩, step124229⟩, True.intro⟩, step124230⟩, True.intro⟩, step124231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31992 : Forces 13 101 9 [1,3,0,7,5,0,6,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67980⟩, True.intro⟩, True.intro⟩, step67981⟩, True.intro⟩, step67982⟩, True.intro⟩, step67983⟩, step67984⟩, True.intro⟩
  decide +kernel

theorem step67985 : Forces 13 101 10 [1,3,0,7,5,0,6,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67986 : Forces 13 101 10 [1,3,9,7,5,0,6,0,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67987 : Forces 13 101 10 [1,3,0,7,5,9,6,0,0,8,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step67988 : Forces 13 101 10 [1,3,0,7,5,0,6,9,0,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step124232 : Forces 13 101 11 [1,3,0,7,5,0,6,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124233 : Forces 13 101 11 [1,3,10,7,5,0,6,0,9,8,0,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step124234 : Forces 13 101 11 [1,3,0,7,5,10,6,0,9,8,0,2] [] Required := by
  refine priced 42 [(1,p 0x19316a18b499310714830a4144a083c718838c2),(3,p 0xc98b50c5a4a948388418420a2c518828c2)] ?_
  decide +kernel

theorem step124235 : Forces 13 101 11 [1,3,0,7,5,0,6,10,9,8,0,2] [] Required := by
  refine priced 100 [(1,p 0xc98b50c5a462d04c831441883c718828c2),(8,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d244831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2)] ?_
  decide +kernel

theorem step124236 : Forces 13 101 11 [1,3,0,7,5,0,6,0,9,8,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step67989 : Forces 13 101 10 [1,3,0,7,5,0,6,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step124232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124233⟩, True.intro⟩, True.intro⟩, step124234⟩, True.intro⟩, step124235⟩, True.intro⟩, True.intro⟩, step124236⟩, True.intro⟩
  decide +kernel

theorem step124237 : Forces 13 101 11 [1,3,0,7,5,0,6,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step124238 : Forces 13 101 11 [1,3,10,7,5,0,6,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step367923 : Forces 13 101 14 [1,3,0,7,5,10,6,0,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step367924 : Forces 13 101 14 [1,3,13,7,5,10,6,0,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367925 : Forces 13 101 14 [1,3,0,7,5,10,6,13,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step367926 : Forces 13 101 14 [1,3,0,7,5,10,6,0,13,8,9,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step287842 : Forces 13 101 13 [1,3,0,7,5,10,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step367923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367925⟩, step367926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198058 : Forces 13 101 12 [1,3,0,7,5,10,6,0,0,8,9,2] [] Required := by
  refine advance 3 5 ?_ step287842
  decide +kernel

theorem step124239 : Forces 13 101 11 [1,3,0,7,5,10,6,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198058
  decide +kernel

theorem step367927 : Forces 13 101 14 [1,3,0,7,5,0,6,10,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367928 : Forces 13 101 14 [1,3,13,7,5,0,6,10,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367929 : Forces 13 101 14 [1,3,0,7,5,13,6,10,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step413601 : Forces 13 101 15 [1,3,0,7,5,0,6,10,13,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413602 : Forces 13 101 15 [1,3,14,7,5,0,6,10,13,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step413603 : Forces 13 101 15 [1,3,0,7,5,14,6,10,13,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step367930 : Forces 13 101 14 [1,3,0,7,5,0,6,10,13,8,9,2] [] Required := by
  refine splitGap ?_ step413601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413602⟩, True.intro⟩, True.intro⟩, step413603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287843 : Forces 13 101 13 [1,3,0,7,5,0,6,10,0,8,9,2] [] Required := by
  refine splitGap ?_ step367927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367928⟩, True.intro⟩, True.intro⟩, step367929⟩, True.intro⟩, True.intro⟩, step367930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198059 : Forces 13 101 12 [1,3,0,7,5,0,6,10,0,8,9,2] [] Required := by
  refine advance 3 5 ?_ step287843
  decide +kernel

theorem step124240 : Forces 13 101 11 [1,3,0,7,5,0,6,10,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198059
  decide +kernel

theorem step367931 : Forces 13 101 14 [1,3,0,7,5,0,6,0,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367932 : Forces 13 101 14 [1,3,13,7,5,0,6,0,10,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367933 : Forces 13 101 14 [1,3,0,7,5,13,6,0,10,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step367934 : Forces 13 101 14 [1,3,0,7,5,0,6,13,10,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step287844 : Forces 13 101 13 [1,3,0,7,5,0,6,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step367931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367932⟩, True.intro⟩, True.intro⟩, step367933⟩, True.intro⟩, step367934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198060 : Forces 13 101 12 [1,3,0,7,5,0,6,0,10,8,9,2] [] Required := by
  refine advance 3 5 ?_ step287844
  decide +kernel

theorem step124241 : Forces 13 101 11 [1,3,0,7,5,0,6,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step198060
  decide +kernel

theorem step67990 : Forces 13 101 10 [1,3,0,7,5,0,6,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step124237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124238⟩, True.intro⟩, True.intro⟩, step124239⟩, True.intro⟩, step124240⟩, step124241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31993 : Forces 13 101 9 [1,3,0,7,5,0,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step67985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67986⟩, True.intro⟩, True.intro⟩, step67987⟩, True.intro⟩, step67988⟩, step67989⟩, True.intro⟩, step67990⟩, True.intro⟩
  decide +kernel

theorem step67991 : Forces 13 101 10 [1,3,0,7,5,0,6,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step67992 : Forces 13 101 10 [1,3,9,7,5,0,6,0,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step67993 : Forces 13 101 10 [1,3,0,7,5,9,6,0,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xcb2a928388418420a34518828c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step198061 : Forces 13 101 12 [1,3,0,7,5,0,6,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step198062 : Forces 13 101 12 [1,3,11,7,5,0,6,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step198063 : Forces 13 101 12 [1,3,0,7,5,11,6,9,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940949c4a4c2c518828c2),(1,p 0x2a4a52),(1,p 0x5294)] ?_
  decide +kernel

theorem step367935 : Forces 13 101 14 [1,3,0,7,5,0,6,9,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367936 : Forces 13 101 14 [1,3,13,7,5,0,6,9,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step367937 : Forces 13 101 14 [1,3,0,7,5,13,6,9,11,0,8,2] [] Required := by
  refine priced 9999 [(233,p 0xc98a48c5205a8e3c618830c2),(465,p 0xc98a48c5205a8e34518828c2),(232,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step413604 : Forces 13 101 15 [1,3,0,7,5,0,6,9,11,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413605 : Forces 13 101 15 [1,3,14,7,5,0,6,9,11,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step413606 : Forces 13 101 15 [1,3,0,7,5,14,6,9,11,13,8,2] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step367938 : Forces 13 101 14 [1,3,0,7,5,0,6,9,11,13,8,2] [] Required := by
  refine splitGap ?_ step413604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413605⟩, True.intro⟩, True.intro⟩, step413606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287845 : Forces 13 101 13 [1,3,0,7,5,0,6,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step367935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367936⟩, True.intro⟩, True.intro⟩, step367937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198064 : Forces 13 101 12 [1,3,0,7,5,0,6,9,11,0,8,2] [] Required := by
  refine advance 3 5 ?_ step287845
  decide +kernel

theorem step367939 : Forces 13 101 14 [1,3,0,7,5,0,6,9,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367940 : Forces 13 101 14 [1,3,13,7,5,0,6,9,0,11,8,2] [] Required := by
  refine priced 8 [(1,p 0x64b4a04a4e4483143988)] ?_
  decide +kernel

theorem step367941 : Forces 13 101 14 [1,3,0,7,5,13,6,9,0,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step413607 : Forces 13 101 15 [1,3,0,7,5,0,6,9,13,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413608 : Forces 13 101 15 [1,3,14,7,5,0,6,9,13,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step413609 : Forces 13 101 15 [1,3,0,7,5,14,6,9,13,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step367942 : Forces 13 101 14 [1,3,0,7,5,0,6,9,13,11,8,2] [] Required := by
  refine splitGap ?_ step413607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413608⟩, True.intro⟩, True.intro⟩, step413609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287846 : Forces 13 101 13 [1,3,0,7,5,0,6,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step367939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367940⟩, True.intro⟩, True.intro⟩, step367941⟩, True.intro⟩, True.intro⟩, step367942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198065 : Forces 13 101 12 [1,3,0,7,5,0,6,9,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step287846
  decide +kernel

theorem step124242 : Forces 13 101 11 [1,3,0,7,5,0,6,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step198061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198062⟩, True.intro⟩, True.intro⟩, step198063⟩, True.intro⟩, True.intro⟩, step198064⟩, step198065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67994 : Forces 13 101 10 [1,3,0,7,5,0,6,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124242
  decide +kernel

theorem step198066 : Forces 13 101 12 [1,3,0,7,5,0,6,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198067 : Forces 13 101 12 [1,3,11,7,5,0,6,0,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step367943 : Forces 13 101 14 [1,3,0,7,5,11,6,0,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367944 : Forces 13 101 14 [1,3,13,7,5,11,6,0,9,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step367945 : Forces 13 101 14 [1,3,0,7,5,11,6,13,9,0,8,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step367946 : Forces 13 101 14 [1,3,0,7,5,11,6,0,9,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step287847 : Forces 13 101 13 [1,3,0,7,5,11,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step367943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367945⟩, True.intro⟩, step367946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198068 : Forces 13 101 12 [1,3,0,7,5,11,6,0,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step287847
  decide +kernel

theorem step367947 : Forces 13 101 14 [1,3,0,7,5,0,6,11,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367948 : Forces 13 101 14 [1,3,13,7,5,0,6,11,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step413610 : Forces 13 101 15 [1,3,0,7,5,13,6,11,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413611 : Forces 13 101 15 [1,3,14,7,5,13,6,11,9,0,8,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step413612 : Forces 13 101 15 [1,3,0,7,5,13,6,11,9,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step367949 : Forces 13 101 14 [1,3,0,7,5,13,6,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step413610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413613 : Forces 13 101 15 [1,3,0,7,5,0,6,11,9,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413614 : Forces 13 101 15 [1,3,14,7,5,0,6,11,9,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step413615 : Forces 13 101 15 [1,3,0,7,5,14,6,11,9,13,8,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step367950 : Forces 13 101 14 [1,3,0,7,5,0,6,11,9,13,8,2] [] Required := by
  refine splitGap ?_ step413613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413614⟩, True.intro⟩, True.intro⟩, step413615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287848 : Forces 13 101 13 [1,3,0,7,5,0,6,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step367947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367948⟩, True.intro⟩, True.intro⟩, step367949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198069 : Forces 13 101 12 [1,3,0,7,5,0,6,11,9,0,8,2] [] Required := by
  refine advance 3 5 ?_ step287848
  decide +kernel

theorem step367951 : Forces 13 101 14 [1,3,0,7,5,0,6,0,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367952 : Forces 13 101 14 [1,3,13,7,5,0,6,0,9,11,8,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step367953 : Forces 13 101 14 [1,3,0,7,5,13,6,0,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step367954 : Forces 13 101 14 [1,3,0,7,5,0,6,13,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step287849 : Forces 13 101 13 [1,3,0,7,5,0,6,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step367951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367952⟩, True.intro⟩, True.intro⟩, step367953⟩, True.intro⟩, step367954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198070 : Forces 13 101 12 [1,3,0,7,5,0,6,0,9,11,8,2] [] Required := by
  refine advance 3 5 ?_ step287849
  decide +kernel

theorem step124243 : Forces 13 101 11 [1,3,0,7,5,0,6,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step198066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198067⟩, True.intro⟩, True.intro⟩, step198068⟩, True.intro⟩, step198069⟩, True.intro⟩, step198070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67995 : Forces 13 101 10 [1,3,0,7,5,0,6,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124243
  decide +kernel

theorem step198071 : Forces 13 101 12 [1,3,0,7,5,0,6,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step198072 : Forces 13 101 12 [1,3,11,7,5,0,6,0,0,9,8,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step198073 : Forces 13 101 12 [1,3,0,7,5,11,6,0,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step198074 : Forces 13 101 12 [1,3,0,7,5,0,6,11,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step367955 : Forces 13 101 14 [1,3,0,7,5,0,6,0,11,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367956 : Forces 13 101 14 [1,3,13,7,5,0,6,0,11,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367957 : Forces 13 101 14 [1,3,0,7,5,13,6,0,11,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step367958 : Forces 13 101 14 [1,3,0,7,5,0,6,13,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step287850 : Forces 13 101 13 [1,3,0,7,5,0,6,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step367955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367956⟩, True.intro⟩, True.intro⟩, step367957⟩, True.intro⟩, step367958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198075 : Forces 13 101 12 [1,3,0,7,5,0,6,0,11,9,8,2] [] Required := by
  refine advance 3 5 ?_ step287850
  decide +kernel

theorem step124244 : Forces 13 101 11 [1,3,0,7,5,0,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step198071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step198072⟩, True.intro⟩, True.intro⟩, step198073⟩, True.intro⟩, step198074⟩, step198075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67996 : Forces 13 101 10 [1,3,0,7,5,0,6,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124244
  decide +kernel

theorem step31994 : Forces 13 101 9 [1,3,0,7,5,0,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step67991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67992⟩, True.intro⟩, True.intro⟩, step67993⟩, True.intro⟩, step67994⟩, step67995⟩, step67996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14405 : Forces 13 101 8 [1,3,0,7,5,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31989⟩, True.intro⟩, True.intro⟩, step31990⟩, True.intro⟩, step31991⟩, step31992⟩, step31993⟩, step31994⟩, True.intro⟩
  decide +kernel

end Pure13L101
