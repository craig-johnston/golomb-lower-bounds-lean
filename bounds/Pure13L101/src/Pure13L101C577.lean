import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13621 : Forces 13 101 8 [1,0,3,0,0,5,0,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step13622 : Forces 13 101 8 [1,7,3,0,0,5,0,0,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x174d33c73986922106)] ?_
  decide +kernel

theorem step13623 : Forces 13 101 8 [1,0,3,7,0,5,0,0,0,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x6594d320e61e314814a3122082)] ?_
  decide +kernel

theorem step29589 : Forces 13 101 9 [1,0,3,0,7,5,0,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step29590 : Forces 13 101 9 [1,8,3,0,7,5,0,0,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step29591 : Forces 13 101 9 [1,0,3,8,7,5,0,0,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step63052 : Forces 13 101 10 [1,0,3,0,7,5,8,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step63053 : Forces 13 101 10 [1,9,3,0,7,5,8,0,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step63054 : Forces 13 101 10 [1,0,3,9,7,5,8,0,0,0,2,4] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step63055 : Forces 13 101 10 [1,0,3,0,7,5,8,9,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step116772 : Forces 13 101 11 [1,0,3,0,7,5,8,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116773 : Forces 13 101 11 [1,10,3,0,7,5,8,0,9,0,2,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step116774 : Forces 13 101 11 [1,0,3,10,7,5,8,0,9,0,2,4] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step116775 : Forces 13 101 11 [1,0,3,0,7,5,8,10,9,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116776 : Forces 13 101 11 [1,0,3,0,7,5,8,0,9,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63056 : Forces 13 101 10 [1,0,3,0,7,5,8,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step116772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116773⟩, True.intro⟩, step116774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116775⟩, True.intro⟩, step116776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63057 : Forces 13 101 10 [1,0,3,0,7,5,8,0,0,9,2,4] [] Required := by
  refine priced 10001 [(937,p 0x653210710830d14830e1882),(313,p 0x5d3210710830d14830e1882),(938,p 0x5d3210710830b10830e1882),(312,p 0x4d1210710830b10830e1882)] ?_
  decide +kernel

theorem step29592 : Forces 13 101 9 [1,0,3,0,7,5,8,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63053⟩, True.intro⟩, step63054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63055⟩, step63056⟩, step63057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63058 : Forces 13 101 10 [1,0,3,0,7,5,0,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63059 : Forces 13 101 10 [1,9,3,0,7,5,0,8,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step63060 : Forces 13 101 10 [1,0,3,9,7,5,0,8,0,0,2,4] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step63061 : Forces 13 101 10 [1,0,3,0,7,5,9,8,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63062 : Forces 13 101 10 [1,0,3,0,7,5,0,8,9,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63063 : Forces 13 101 10 [1,0,3,0,7,5,0,8,0,9,2,4] [] Required := by
  refine priced 9999 [(283,p 0xc98941320e610728d1883162882),(283,p 0xc98941320e610728d1883122082),(1132,p 0xb92941120e60e728b14830e1882),(377,p 0x94a439ce10840e1882)] ?_
  decide +kernel

theorem step29593 : Forces 13 101 9 [1,0,3,0,7,5,0,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63059⟩, True.intro⟩, step63060⟩, True.intro⟩, True.intro⟩, step63061⟩, True.intro⟩, step63062⟩, step63063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63064 : Forces 13 101 10 [1,0,3,0,7,5,0,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step63065 : Forces 13 101 10 [1,9,3,0,7,5,0,0,8,0,2,4] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step63066 : Forces 13 101 10 [1,0,3,9,7,5,0,0,8,0,2,4] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step116777 : Forces 13 101 11 [1,0,3,0,7,5,9,0,8,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116778 : Forces 13 101 11 [1,10,3,0,7,5,9,0,8,0,2,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step116779 : Forces 13 101 11 [1,0,3,10,7,5,9,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116780 : Forces 13 101 11 [1,0,3,0,7,5,9,10,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116781 : Forces 13 101 11 [1,0,3,0,7,5,9,0,8,10,2,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step63067 : Forces 13 101 10 [1,0,3,0,7,5,9,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step116777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116778⟩, True.intro⟩, step116779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116780⟩, True.intro⟩, step116781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63068 : Forces 13 101 10 [1,0,3,0,7,5,0,9,8,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63069 : Forces 13 101 10 [1,0,3,0,7,5,0,0,8,9,2,4] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step29594 : Forces 13 101 9 [1,0,3,0,7,5,0,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63065⟩, True.intro⟩, step63066⟩, True.intro⟩, True.intro⟩, step63067⟩, step63068⟩, True.intro⟩, step63069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29595 : Forces 13 101 9 [1,0,3,0,7,5,0,0,0,8,2,4] [] Required := by
  refine priced 10001 [(588,p 0x195d320e610728d1883122082),(294,p 0x1955120e610728d1883122082),(589,p 0x194d120e60e728b14830e1882),(588,p 0x2689e39cc10840e1882)] ?_
  decide +kernel

theorem step13624 : Forces 13 101 8 [1,0,3,0,7,5,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29590⟩, True.intro⟩, step29591⟩, True.intro⟩, True.intro⟩, step29592⟩, step29593⟩, step29594⟩, step29595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29596 : Forces 13 101 9 [1,0,3,0,0,5,7,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step29597 : Forces 13 101 9 [1,8,3,0,0,5,7,0,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step29598 : Forces 13 101 9 [1,0,3,8,0,5,7,0,0,0,2,4] [] Required := by
  refine priced 10002 [(1333,p 0x32ca64a0e25061e314818a3122082),(334,p 0x6534c841c420c18a5122082),(500,p 0xb5284210)] ?_
  decide +kernel

theorem step63070 : Forces 13 101 10 [1,0,3,0,8,5,7,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step63071 : Forces 13 101 10 [1,9,3,0,8,5,7,0,0,0,2,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step63072 : Forces 13 101 10 [1,0,3,9,8,5,7,0,0,0,2,4] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step63073 : Forces 13 101 10 [1,0,3,0,8,5,7,9,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step116782 : Forces 13 101 11 [1,0,3,0,8,5,7,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116783 : Forces 13 101 11 [1,10,3,0,8,5,7,0,9,0,2,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step116784 : Forces 13 101 11 [1,0,3,10,8,5,7,0,9,0,2,4] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step116785 : Forces 13 101 11 [1,0,3,0,8,5,7,10,9,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116786 : Forces 13 101 11 [1,0,3,0,8,5,7,0,9,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63074 : Forces 13 101 10 [1,0,3,0,8,5,7,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step116782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116783⟩, True.intro⟩, step116784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116785⟩, True.intro⟩, step116786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63075 : Forces 13 101 10 [1,0,3,0,8,5,7,0,0,9,2,4] [] Required := by
  refine priced 10001 [(937,p 0x653210710830d14830e1882),(313,p 0x5d3210710830d14830e1882),(938,p 0x5d3210710830b10830e1882),(312,p 0x4d1210710830b10830e1882)] ?_
  decide +kernel

theorem step29599 : Forces 13 101 9 [1,0,3,0,8,5,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63071⟩, True.intro⟩, step63072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63073⟩, step63074⟩, step63075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29600 : Forces 13 101 9 [1,0,3,0,0,5,7,8,0,0,2,4] [] Required := by
  refine priced 10000 [(357,p 0x32c98940c49c624c4d120831a3082),(357,p 0x32b92940949c4a4c3cb1483122082),(357,p 0x194c94a04a4e34910830e1882),(358,p 0x324a5234910830e1882),(357,p 0x2e4a5234910830e1882)] ?_
  decide +kernel

theorem step63076 : Forces 13 101 10 [1,0,3,0,0,5,7,0,8,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step63077 : Forces 13 101 10 [1,9,3,0,0,5,7,0,8,0,2,4] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step63078 : Forces 13 101 10 [1,0,3,9,0,5,7,0,8,0,2,4] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step116787 : Forces 13 101 11 [1,0,3,0,9,5,7,0,8,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116788 : Forces 13 101 11 [1,10,3,0,9,5,7,0,8,0,2,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step116789 : Forces 13 101 11 [1,0,3,10,9,5,7,0,8,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step116790 : Forces 13 101 11 [1,0,3,0,9,5,7,10,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116791 : Forces 13 101 11 [1,0,3,0,9,5,7,0,8,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63079 : Forces 13 101 10 [1,0,3,0,9,5,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step116787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116788⟩, True.intro⟩, step116789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116790⟩, True.intro⟩, step116791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63080 : Forces 13 101 10 [1,0,3,0,0,5,7,9,8,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63081 : Forces 13 101 10 [1,0,3,0,0,5,7,0,8,9,2,4] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step29601 : Forces 13 101 9 [1,0,3,0,0,5,7,0,8,0,2,4] [] Required := by
  refine splitGap ?_ step63076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63077⟩, True.intro⟩, step63078⟩, step63079⟩, True.intro⟩, True.intro⟩, step63080⟩, True.intro⟩, step63081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29602 : Forces 13 101 9 [1,0,3,0,0,5,7,0,0,8,2,4] [] Required := by
  refine priced 9999 [(128,p 0x1964a41c4a0c44f1c83122082),(513,p 0x1954941c420c3cd1883122082),(256,p 0x194c941c420c3cd1083122082),(770,p 0x174c841c420c3cb10830e1882),(384,p 0x1344841c420c34910830e1882)] ?_
  decide +kernel

theorem step13625 : Forces 13 101 8 [1,0,3,0,0,5,7,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29597⟩, True.intro⟩, step29598⟩, step29599⟩, True.intro⟩, True.intro⟩, step29600⟩, step29601⟩, step29602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29603 : Forces 13 101 9 [1,0,3,0,0,5,0,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step29604 : Forces 13 101 9 [1,8,3,0,0,5,0,7,0,0,2,4] [] Required := by
  refine priced 4 [(1,p 0xba64a504473986922106),(1,p 0x2e992940739c6922106)] ?_
  decide +kernel

theorem step29605 : Forces 13 101 9 [1,0,3,8,0,5,0,7,0,0,2,4] [] Required := by
  refine priced 10001 [(110,p 0x32c98941930e626414820a31a3082),(256,p 0x32c98941324e61e314818a3122082),(843,p 0x32b92941320e61a314818a3122082),(201,p 0x32b92941120e61a314814a3122082),(275,p 0x65325282241cc14a50e1882)] ?_
  decide +kernel

theorem step63082 : Forces 13 101 10 [1,0,3,0,8,5,0,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63083 : Forces 13 101 10 [1,9,3,0,8,5,0,7,0,0,2,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step63084 : Forces 13 101 10 [1,0,3,9,8,5,0,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63085 : Forces 13 101 10 [1,0,3,0,8,5,9,7,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63086 : Forces 13 101 10 [1,0,3,0,8,5,0,7,9,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63087 : Forces 13 101 10 [1,0,3,0,8,5,0,7,0,9,2,4] [] Required := by
  refine priced 10004 [(313,p 0xc98941324e610728d1883162882),(312,p 0xc98941324e610728d1883122082),(313,p 0xc98941320e610728d1883122082),(937,p 0x94a488e730910830e1882)] ?_
  decide +kernel

theorem step29606 : Forces 13 101 9 [1,0,3,0,8,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63083⟩, True.intro⟩, step63084⟩, True.intro⟩, True.intro⟩, step63085⟩, True.intro⟩, step63086⟩, step63087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29607 : Forces 13 101 9 [1,0,3,0,0,5,8,7,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step29608 : Forces 13 101 9 [1,0,3,0,0,5,0,7,8,0,2,4] [] Required := by
  refine priced 10000 [(455,p 0x32629231482649cc44d1883162882),(454,p 0x32629231482649cc44d1883122082),(909,p 0x2d4a2239cc34910830e1882)] ?_
  decide +kernel

theorem step29609 : Forces 13 101 9 [1,0,3,0,0,5,0,7,0,8,2,4] [] Required := by
  refine priced 10001 [(1000,p 0x1931282641cc44d1883122082),(667,p 0x25292241cc34910830e1882),(333,p 0x94a439ce34910830e1882)] ?_
  decide +kernel

theorem step13626 : Forces 13 101 8 [1,0,3,0,0,5,0,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29604⟩, True.intro⟩, step29605⟩, step29606⟩, True.intro⟩, step29607⟩, True.intro⟩, step29608⟩, step29609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29610 : Forces 13 101 9 [1,0,3,0,0,5,0,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step29611 : Forces 13 101 9 [1,8,3,0,0,5,0,0,7,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x16a5133c73986922106)] ?_
  decide +kernel

theorem step29612 : Forces 13 101 9 [1,0,3,8,0,5,0,0,7,0,2,4] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step63088 : Forces 13 101 10 [1,0,3,0,8,5,0,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step63089 : Forces 13 101 10 [1,9,3,0,8,5,0,0,7,0,2,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step63090 : Forces 13 101 10 [1,0,3,9,8,5,0,0,7,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step116792 : Forces 13 101 11 [1,0,3,0,8,5,9,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116793 : Forces 13 101 11 [1,10,3,0,8,5,9,0,7,0,2,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step116794 : Forces 13 101 11 [1,0,3,10,8,5,9,0,7,0,2,4] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step116795 : Forces 13 101 11 [1,0,3,0,8,5,9,10,7,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116796 : Forces 13 101 11 [1,0,3,0,8,5,9,0,7,10,2,4] [] Required := by
  refine priced 10000 [(48,p 0x325a0e290612829120831a3082),(104,p 0x325a0e290612828f1c831a3082),(48,p 0x325a0e290610828f1c831a3082),(19,p 0x325a0e210610828f1c83162882),(200,p 0x325a0e210610828d1883162882),(200,p 0x32520e210610828d1883162882),(19,p 0x2e520e210610828d1883162882),(19,p 0x17210710830d1483162882),(57,p 0x17210710830b1483122082),(57,p 0x15210710830b1483122082),(915,p 0x890838910830e1882)] ?_
  decide +kernel

theorem step63091 : Forces 13 101 10 [1,0,3,0,8,5,9,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step116792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116793⟩, True.intro⟩, step116794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116795⟩, True.intro⟩, step116796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63092 : Forces 13 101 10 [1,0,3,0,8,5,0,9,7,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63093 : Forces 13 101 10 [1,0,3,0,8,5,0,0,7,9,2,4] [] Required := by
  refine priced 10000 [(48,p 0x65728e612729120831a3082),(104,p 0x65728e612728f1c831a3082),(48,p 0x65728e610728f1c831a3082),(19,p 0x65720e610728f1c83162882),(200,p 0x65720e610728d1883162882),(200,p 0x65520e610728d1883162882),(19,p 0x5d520e610728d1883162882),(19,p 0x5d120e60e728d1483162882),(57,p 0x5d120e60e728b1483122082),(38,p 0x55120e60e728b1483122082),(19,p 0x2a890730b1483122082),(915,p 0x2288e730910830e1882)] ?_
  decide +kernel

theorem step29613 : Forces 13 101 9 [1,0,3,0,8,5,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63089⟩, True.intro⟩, step63090⟩, True.intro⟩, True.intro⟩, step63091⟩, step63092⟩, True.intro⟩, step63093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63094 : Forces 13 101 10 [1,0,3,0,0,5,8,0,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step63095 : Forces 13 101 10 [1,9,3,0,0,5,8,0,7,0,2,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step63096 : Forces 13 101 10 [1,0,3,9,0,5,8,0,7,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step116797 : Forces 13 101 11 [1,0,3,0,9,5,8,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step116798 : Forces 13 101 11 [1,10,3,0,9,5,8,0,7,0,2,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step116799 : Forces 13 101 11 [1,0,3,10,9,5,8,0,7,0,2,4] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step116800 : Forces 13 101 11 [1,0,3,0,9,5,8,10,7,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314816a38f1c83162882),(417,p 0x2d4a0e1882),(833,p 0xa1082)] ?_
  decide +kernel

theorem step116801 : Forces 13 101 11 [1,0,3,0,9,5,8,0,7,10,2,4] [] Required := by
  refine priced 10000 [(48,p 0x325a0e290612829120831a3082),(104,p 0x325a0e290612828f1c831a3082),(48,p 0x325a0e290610828f1c831a3082),(19,p 0x325a0e210610828f1c83162882),(200,p 0x325a0e210610828d1883162882),(200,p 0x32520e210610828d1883162882),(19,p 0x2e520e210610828d1883162882),(19,p 0x17210710830d1483162882),(57,p 0x17210710830b1483122082),(57,p 0x15210710830b1483122082),(915,p 0x890838910830e1882)] ?_
  decide +kernel

theorem step63097 : Forces 13 101 10 [1,0,3,0,9,5,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step116797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step116798⟩, True.intro⟩, step116799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116800⟩, True.intro⟩, step116801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63098 : Forces 13 101 10 [1,0,3,0,0,5,8,9,7,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63099 : Forces 13 101 10 [1,0,3,0,0,5,8,0,7,9,2,4] [] Required := by
  refine priced 10000 [(48,p 0x64b41c520c4d120831a3082),(104,p 0x64b41c520c4cf1c831a3082),(48,p 0x64b41c520c44f1c831a3082),(19,p 0x64b41c420c44f1c83162882),(200,p 0x64b41c420c44d1883162882),(200,p 0x64a41c420c44d1883162882),(19,p 0x5ca41c420c44d1883162882),(19,p 0x5c841c420c3cd1483162882),(57,p 0x5c841c420c3cb1483122082),(38,p 0x54841c420c3cb1483122082),(19,p 0x54841c420c34b1483122082),(915,p 0x22420e34910830e1882)] ?_
  decide +kernel

theorem step29614 : Forces 13 101 9 [1,0,3,0,0,5,8,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step63094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63095⟩, True.intro⟩, step63096⟩, step63097⟩, True.intro⟩, True.intro⟩, step63098⟩, True.intro⟩, step63099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63100 : Forces 13 101 10 [1,0,3,0,0,5,0,8,7,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step186426 : Forces 13 101 12 [1,9,3,0,0,5,0,8,7,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step186427 : Forces 13 101 12 [1,9,3,11,0,5,0,8,7,0,2,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(1379,p 0xc96a49120e61a2948),(1379,p 0x739c294a)] ?_
  decide +kernel

theorem step186428 : Forces 13 101 12 [1,9,3,0,11,5,0,8,7,0,2,4] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730839468c41852082902),(555,p 0xc98a48c520992730839468c41842082102),(1111,p 0x39ce)] ?_
  decide +kernel

theorem step186429 : Forces 13 101 12 [1,9,3,0,0,5,11,8,7,0,2,4] [] Required := by
  refine priced 2 [(1,p 0xb5286922106)] ?_
  decide +kernel

theorem step186430 : Forces 13 101 12 [1,9,3,0,0,5,0,8,7,11,2,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116802 : Forces 13 101 11 [1,9,3,0,0,5,0,8,7,0,2,4] [] Required := by
  refine splitGap ?_ step186426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186427⟩, step186428⟩, True.intro⟩, step186429⟩, True.intro⟩, True.intro⟩, step186430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63101 : Forces 13 101 10 [1,9,3,0,0,5,0,8,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116802
  decide +kernel

theorem step63102 : Forces 13 101 10 [1,0,3,9,0,5,0,8,7,0,2,4] [] Required := by
  refine priced 10000 [(256,p 0x19314918a41324e61e314818a3162882),(385,p 0x19314916a41324e61e314818a3122082),(385,p 0xc98a49324e61e314818a3122082),(384,p 0xc98a49324e61a314818a3122082),(257,p 0xf1ce60e1882)] ?_
  decide +kernel

theorem step63103 : Forces 13 101 10 [1,0,3,0,9,5,0,8,7,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63104 : Forces 13 101 10 [1,0,3,0,0,5,9,8,7,0,2,4] [] Required := by
  refine priced 10002 [(172,p 0x64c5245a9044d1883122082),(862,p 0x64c5245a9044d1483122082),(173,p 0x32629244d1483122082),(690,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step63105 : Forces 13 101 10 [1,0,3,0,0,5,0,8,7,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step29615 : Forces 13 101 9 [1,0,3,0,0,5,0,8,7,0,2,4] [] Required := by
  refine splitGap ?_ step63100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63101⟩, True.intro⟩, step63102⟩, step63103⟩, True.intro⟩, step63104⟩, True.intro⟩, True.intro⟩, step63105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29616 : Forces 13 101 9 [1,0,3,0,0,5,0,0,7,8,2,4] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step13627 : Forces 13 101 8 [1,0,3,0,0,5,0,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step29610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29611⟩, True.intro⟩, step29612⟩, step29613⟩, True.intro⟩, step29614⟩, step29615⟩, True.intro⟩, step29616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13628 : Forces 13 101 8 [1,0,3,0,0,5,0,0,0,7,2,4] [] Required := by
  refine priced 10 [(1,p 0x32ba641cc44d1883122082),(1,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step6451 : Forces 13 101 7 [1,0,3,0,0,5,0,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step13621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13622⟩, True.intro⟩, step13623⟩, step13624⟩, True.intro⟩, step13625⟩, step13626⟩, step13627⟩, step13628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2526 : Forces 13 101 6 [1,0,3,0,0,5,0,0,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6451
  decide +kernel

end Pure13L101
