import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29706 : Forces 13 101 9 [1,0,0,3,0,7,5,0,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step116984 : Forces 13 101 11 [1,8,0,3,0,7,5,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step116985 : Forces 13 101 11 [1,8,10,3,0,7,5,0,0,0,2,4] [] Required := by
  refine priced 10000 [(435,p 0x6594c941c4a0c3c72902946),(435,p 0x32ca64a0e21061e3148),(434,p 0x32ba64a0e21061e3148),(870,p 0x194d321071a2948),(435,p 0x264210)] ?_
  decide +kernel

theorem step116986 : Forces 13 101 11 [1,8,0,3,10,7,5,0,0,0,2,4] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step186634 : Forces 13 101 12 [1,8,0,3,0,7,5,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186635 : Forces 13 101 12 [1,8,11,3,0,7,5,10,0,0,2,4] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step186636 : Forces 13 101 12 [1,8,0,3,11,7,5,10,0,0,2,4] [] Required := by
  refine priced 10000 [(690,p 0x32c98940b49c4a4c3c518828c2),(344,p 0x195c94a04a4e2c418820c2),(345,p 0x5a94)] ?_
  decide +kernel

theorem step186637 : Forces 13 101 12 [1,8,0,3,0,7,5,10,11,0,2,4] [] Required := by
  refine priced 9998 [(385,p 0x3262922d482239482c418820c2),(384,p 0x1931491e39482c418820c2),(385,p 0x1931491e394824418820c2),(384,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step409887 : Forces 13 101 15 [1,8,0,3,0,7,5,10,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409888 : Forces 13 101 15 [1,8,14,3,0,7,5,10,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step409889 : Forces 13 101 15 [1,8,0,3,14,7,5,10,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step445394 : Forces 13 101 17 [1,8,0,3,0,7,5,10,14,11,2,4] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step445395 : Forces 13 101 17 [1,8,16,3,0,7,5,10,14,11,2,4] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step445396 : Forces 13 101 17 [1,8,0,3,16,7,5,10,14,11,2,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step434767 : Forces 13 101 16 [1,8,0,3,0,7,5,10,14,11,2,4] [] Required := by
  refine splitGap ?_ step445394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445395⟩, True.intro⟩, step445396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409890 : Forces 13 101 15 [1,8,0,3,0,7,5,10,14,11,2,4] [] Required := by
  refine advance 6 8 ?_ step434767
  decide +kernel

theorem step361024 : Forces 13 101 14 [1,8,0,3,0,7,5,10,0,11,2,4] [] Required := by
  refine splitGap ?_ step409887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409888⟩, True.intro⟩, step409889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275065 : Forces 13 101 13 [1,8,0,3,0,7,5,10,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361024
  decide +kernel

theorem step186638 : Forces 13 101 12 [1,8,0,3,0,7,5,10,0,11,2,4] [] Required := by
  refine advance 5 7 ?_ step275065
  decide +kernel

theorem step116987 : Forces 13 101 11 [1,8,0,3,0,7,5,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step186634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186635⟩, True.intro⟩, step186636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186637⟩, step186638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116988 : Forces 13 101 11 [1,8,0,3,0,7,5,0,10,0,2,4] [] Required := by
  refine priced 10003 [(714,p 0x1931492e4a0e25061e39482c418820c2),(715,p 0x193149264a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step116989 : Forces 13 101 11 [1,8,0,3,0,7,5,0,0,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63271 : Forces 13 101 10 [1,8,0,3,0,7,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step116984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116985⟩, True.intro⟩, step116986⟩, True.intro⟩, True.intro⟩, step116987⟩, step116988⟩, step116989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29707 : Forces 13 101 9 [1,8,0,3,0,7,5,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63271
  decide +kernel

theorem step29708 : Forces 13 101 9 [1,0,8,3,0,7,5,0,0,0,2,4] [] Required := by
  refine priced 10001 [(40,p 0x32cb2620e310626414820a31e3882),(181,p 0x32cb2620e2d0622414820a31a3082),(60,p 0x32ca64a0e21061e394818a3122082),(904,p 0x19653250710830f18a4122082),(60,p 0x195d3250710830f18a4122082),(261,p 0x194d3210710830d18a4122082)] ?_
  decide +kernel

theorem step29709 : Forces 13 101 9 [1,0,0,3,8,7,5,0,0,0,2,4] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step63272 : Forces 13 101 10 [1,0,0,3,0,7,5,8,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step186639 : Forces 13 101 12 [1,9,0,3,0,7,5,8,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186640 : Forces 13 101 12 [1,9,11,3,0,7,5,8,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step186641 : Forces 13 101 12 [1,9,0,3,11,7,5,8,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step186642 : Forces 13 101 12 [1,9,0,3,0,7,5,8,11,0,2,4] [] Required := by
  refine priced 9998 [(385,p 0x3262922d482239482c418820c2),(384,p 0x1931491e39482c418820c2),(385,p 0x1931491e394824418820c2),(384,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step186643 : Forces 13 101 12 [1,9,0,3,0,7,5,8,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step116990 : Forces 13 101 11 [1,9,0,3,0,7,5,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step186639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186640⟩, True.intro⟩, step186641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186642⟩, step186643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63273 : Forces 13 101 10 [1,9,0,3,0,7,5,8,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116990
  decide +kernel

theorem step63274 : Forces 13 101 10 [1,0,9,3,0,7,5,8,0,0,2,4] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step63275 : Forces 13 101 10 [1,0,0,3,9,7,5,8,0,0,2,4] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step63276 : Forces 13 101 10 [1,0,0,3,0,7,5,8,9,0,2,4] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step63277 : Forces 13 101 10 [1,0,0,3,0,7,5,8,0,9,2,4] [] Required := by
  refine priced 9998 [(294,p 0xc98940c49c5a4c4482906922082),(588,p 0x6494a04a4e3c62904922082),(2059,p 0x4a522c529048a1082)] ?_
  decide +kernel

theorem step29710 : Forces 13 101 9 [1,0,0,3,0,7,5,8,0,0,2,4] [] Required := by
  refine splitGap ?_ step63272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63273⟩, step63274⟩, True.intro⟩, step63275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63276⟩, step63277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29711 : Forces 13 101 9 [1,0,0,3,0,7,5,0,8,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x3262925c941c4a0c4472906922082),(294,p 0x3262925c941c4a0c4472905922082),(294,p 0x3262924c941c4a0c3c72905922082),(589,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step29712 : Forces 13 101 9 [1,0,0,3,0,7,5,0,0,8,2,4] [] Required := by
  refine priced 9998 [(128,p 0x1964c41c5a0c44829079a3082),(1154,p 0x1954941c420c3c72905922082),(128,p 0x44841c48a1082),(769,p 0x21080a1082)] ?_
  decide +kernel

theorem step13673 : Forces 13 101 8 [1,0,0,3,0,7,5,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step29706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29707⟩, step29708⟩, True.intro⟩, step29709⟩, True.intro⟩, True.intro⟩, step29710⟩, step29711⟩, step29712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29713 : Forces 13 101 9 [1,0,0,3,0,0,5,7,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step116991 : Forces 13 101 11 [1,8,0,3,0,0,5,7,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step116992 : Forces 13 101 11 [1,8,10,3,0,0,5,7,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x1964c4a05a4e4cf1ca40a51852882942),(2,p 0x65725281293913452902946),(7,p 0x65325281293913452902946),(2,p 0x32992940949c8962948),(1,p 0x5c94a4294a)] ?_
  decide +kernel

theorem step116993 : Forces 13 101 11 [1,8,0,3,10,0,5,7,0,0,2,4] [] Required := by
  refine priced 9998 [(806,p 0x1964c4a05a4e4c831441883c518828c2),(54,p 0x65325281e318a2c418820c2),(162,p 0xc92948631820c6),(53,p 0x6494a420c6),(162,p 0xb52820c6)] ?_
  decide +kernel

theorem step186644 : Forces 13 101 12 [1,8,0,3,0,10,5,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186645 : Forces 13 101 12 [1,8,11,3,0,10,5,7,0,0,2,4] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step186646 : Forces 13 101 12 [1,8,0,3,11,10,5,7,0,0,2,4] [] Required := by
  refine priced 10000 [(690,p 0x32c98940b49c4a4c3c518828c2),(344,p 0x195c94a04a4e2c418820c2),(345,p 0x5a94)] ?_
  decide +kernel

theorem step186647 : Forces 13 101 12 [1,8,0,3,0,10,5,7,11,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step409891 : Forces 13 101 15 [1,8,0,3,0,10,5,7,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409892 : Forces 13 101 15 [1,8,14,3,0,10,5,7,0,11,2,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step409893 : Forces 13 101 15 [1,8,0,3,14,10,5,7,0,11,2,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step409894 : Forces 13 101 15 [1,8,0,3,0,10,5,7,14,11,2,4] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step361025 : Forces 13 101 14 [1,8,0,3,0,10,5,7,0,11,2,4] [] Required := by
  refine splitGap ?_ step409891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409892⟩, True.intro⟩, step409893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275066 : Forces 13 101 13 [1,8,0,3,0,10,5,7,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361025
  decide +kernel

theorem step186648 : Forces 13 101 12 [1,8,0,3,0,10,5,7,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step275066
  decide +kernel

theorem step116994 : Forces 13 101 11 [1,8,0,3,0,10,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186645⟩, True.intro⟩, step186646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186647⟩, step186648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116995 : Forces 13 101 11 [1,8,0,3,0,0,5,7,10,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c9a2414834518828c2),(834,p 0x631818c6)] ?_
  decide +kernel

theorem step116996 : Forces 13 101 11 [1,8,0,3,0,0,5,7,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63278 : Forces 13 101 10 [1,8,0,3,0,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step116991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116992⟩, True.intro⟩, step116993⟩, step116994⟩, True.intro⟩, True.intro⟩, step116995⟩, step116996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29714 : Forces 13 101 9 [1,8,0,3,0,0,5,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63278
  decide +kernel

theorem step29715 : Forces 13 101 9 [1,0,8,3,0,0,5,7,0,0,2,4] [] Required := by
  refine priced 10005 [(323,p 0x32c98940c49c9a241481ca3162882),(1129,p 0x32b92940949c89e294814a3122082),(161,p 0xc92949114a50e1882)] ?_
  decide +kernel

theorem step29716 : Forces 13 101 9 [1,0,0,3,8,0,5,7,0,0,2,4] [] Required := by
  refine priced 11 [(1,p 0x32c98940b49c89062883107962882)] ?_
  decide +kernel

theorem step63279 : Forces 13 101 10 [1,0,0,3,0,8,5,7,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step186649 : Forces 13 101 12 [1,9,0,3,0,8,5,7,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186650 : Forces 13 101 12 [1,9,11,3,0,8,5,7,0,0,2,4] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step186651 : Forces 13 101 12 [1,9,0,3,11,8,5,7,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step186652 : Forces 13 101 12 [1,9,0,3,0,8,5,7,11,0,2,4] [] Required := by
  refine priced 9997 [(833,p 0x64c5246290314722414834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step186653 : Forces 13 101 12 [1,9,0,3,0,8,5,7,0,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step116997 : Forces 13 101 11 [1,9,0,3,0,8,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step186649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186650⟩, True.intro⟩, step186651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186652⟩, step186653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63280 : Forces 13 101 10 [1,9,0,3,0,8,5,7,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step116997
  decide +kernel

theorem step63281 : Forces 13 101 10 [1,0,9,3,0,8,5,7,0,0,2,4] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step63282 : Forces 13 101 10 [1,0,0,3,9,8,5,7,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step63283 : Forces 13 101 10 [1,0,0,3,0,8,5,7,9,0,2,4] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step63284 : Forces 13 101 10 [1,0,0,3,0,8,5,7,0,9,2,4] [] Required := by
  refine priced 9998 [(294,p 0xc98940c49c5a4c4482906922082),(588,p 0x6494a04a4e3c62904922082),(2059,p 0x4a522c529048a1082)] ?_
  decide +kernel

theorem step29717 : Forces 13 101 9 [1,0,0,3,0,8,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step63279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63280⟩, step63281⟩, True.intro⟩, step63282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63283⟩, step63284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29718 : Forces 13 101 9 [1,0,0,3,0,0,5,7,8,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934482906962882),(834,p 0x631848a1082)] ?_
  decide +kernel

theorem step29719 : Forces 13 101 9 [1,0,0,3,0,0,5,7,0,8,2,4] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482906962882),(357,p 0x12948f2c529048a1082),(358,p 0x4a523c529448a1082),(357,p 0x3c529448a1082),(357,p 0x48a1082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step13674 : Forces 13 101 8 [1,0,0,3,0,0,5,7,0,0,2,4] [] Required := by
  refine splitGap ?_ step29713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29714⟩, step29715⟩, True.intro⟩, step29716⟩, step29717⟩, True.intro⟩, True.intro⟩, step29718⟩, step29719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13675 : Forces 13 101 8 [1,0,0,3,0,0,5,0,7,0,2,4] [] Required := by
  refine priced 10001 [(417,p 0x64c524c9683934472906962882),(416,p 0x64c524a9283933c72905922082),(417,p 0x64c52499283913c62905922082)] ?_
  decide +kernel

theorem step13676 : Forces 13 101 8 [1,0,0,3,0,0,5,0,0,7,2,4] [] Required := by
  refine priced 10003 [(87,p 0x32c9883934472906962882),(58,p 0x32c9883933c72905922082),(88,p 0x32c9683913c72905922082),(29,p 0x32b9283913c72905922082),(814,p 0x32a9283913c72905922082),(29,p 0x32a9283913452904922082),(1017,p 0x26890838f2c529048a1082),(581,p 0xa1082)] ?_
  decide +kernel

theorem step13677 : Forces 13 101 8 [1,0,0,3,0,0,0,5,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step63285 : Forces 13 101 10 [1,7,0,3,0,0,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step63286 : Forces 13 101 10 [1,7,9,3,0,0,0,5,0,0,2,4] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step63287 : Forces 13 101 10 [1,7,0,3,9,0,0,5,0,0,2,4] [] Required := by
  refine priced 9996 [(345,p 0x32c989417448314418834518828c2),(345,p 0x32c989413448314418834518828c2),(344,p 0x32c98941344831441882c518828c2)] ?_
  decide +kernel

theorem step116998 : Forces 13 101 11 [1,7,0,3,0,9,0,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116999 : Forces 13 101 11 [1,7,10,3,0,9,0,5,0,0,2,4] [] Required := by
  refine priced 10000 [(588,p 0x1964c4a0992730f1ca40c51852882942),(588,p 0x32b92941320e61a3148),(589,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step117000 : Forces 13 101 11 [1,7,0,3,10,9,0,5,0,0,2,4] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0b92730839441c834518828c2),(667,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step186654 : Forces 13 101 12 [1,7,0,3,0,9,10,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186655 : Forces 13 101 12 [1,7,11,3,0,9,10,5,0,0,2,4] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step186656 : Forces 13 101 12 [1,7,0,3,11,9,10,5,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step275067 : Forces 13 101 13 [1,7,0,3,0,9,10,5,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275068 : Forces 13 101 13 [1,7,12,3,0,9,10,5,11,0,2,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step275069 : Forces 13 101 13 [1,7,0,3,12,9,10,5,11,0,2,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step275070 : Forces 13 101 13 [1,7,0,3,0,9,10,5,11,12,2,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step186657 : Forces 13 101 12 [1,7,0,3,0,9,10,5,11,0,2,4] [] Required := by
  refine splitGap ?_ step275067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275068⟩, True.intro⟩, step275069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275071 : Forces 13 101 13 [1,7,0,3,0,9,10,5,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step275072 : Forces 13 101 13 [1,7,12,3,0,9,10,5,0,11,2,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step275073 : Forces 13 101 13 [1,7,0,3,12,9,10,5,0,11,2,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step275074 : Forces 13 101 13 [1,7,0,3,0,9,10,5,12,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step186658 : Forces 13 101 12 [1,7,0,3,0,9,10,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step275071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275072⟩, True.intro⟩, step275073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117001 : Forces 13 101 11 [1,7,0,3,0,9,10,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step186654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186655⟩, True.intro⟩, step186656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186657⟩, step186658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186659 : Forces 13 101 12 [1,7,0,3,0,9,0,5,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186660 : Forces 13 101 12 [1,7,11,3,0,9,0,5,10,0,2,4] [] Required := by
  refine priced 5 [(1,p 0x192d492641cc3462902946)] ?_
  decide +kernel

theorem step186661 : Forces 13 101 12 [1,7,0,3,11,9,0,5,10,0,2,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step275075 : Forces 13 101 13 [1,7,0,3,0,9,11,5,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275076 : Forces 13 101 13 [1,7,12,3,0,9,11,5,10,0,2,4] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step275077 : Forces 13 101 13 [1,7,0,3,12,9,11,5,10,0,2,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step275078 : Forces 13 101 13 [1,7,0,3,0,9,11,5,10,12,2,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step186662 : Forces 13 101 12 [1,7,0,3,0,9,11,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step275075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275076⟩, True.intro⟩, step275077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186663 : Forces 13 101 12 [1,7,0,3,0,9,0,5,10,11,2,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step117002 : Forces 13 101 11 [1,7,0,3,0,9,0,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step186659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186660⟩, True.intro⟩, step186661⟩, True.intro⟩, step186662⟩, True.intro⟩, True.intro⟩, step186663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186664 : Forces 13 101 12 [1,7,0,3,0,9,0,5,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186665 : Forces 13 101 12 [1,7,11,3,0,9,0,5,0,10,2,4] [] Required := by
  refine priced 10 [(1,p 0xc9494111ce61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step186666 : Forces 13 101 12 [1,7,0,3,11,9,0,5,0,10,2,4] [] Required := by
  refine priced 10000 [(333,p 0x64c4a0b92730839441c834518828c2),(667,p 0x64c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step186667 : Forces 13 101 12 [1,7,0,3,0,9,11,5,0,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step186668 : Forces 13 101 12 [1,7,0,3,0,9,0,5,11,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step117003 : Forces 13 101 11 [1,7,0,3,0,9,0,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step186664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186665⟩, True.intro⟩, step186666⟩, True.intro⟩, step186667⟩, True.intro⟩, step186668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63288 : Forces 13 101 10 [1,7,0,3,0,9,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step116998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116999⟩, True.intro⟩, step117000⟩, True.intro⟩, step117001⟩, True.intro⟩, step117002⟩, step117003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117004 : Forces 13 101 11 [1,7,0,3,0,0,9,5,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step117005 : Forces 13 101 11 [1,7,10,3,0,0,9,5,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x1964c4a05a4e4cf1ca40a51852882942),(2,p 0x65725281293913452902946),(7,p 0x65325281293913452902946),(2,p 0x32992940949c8962948),(1,p 0x5c94a4294a)] ?_
  decide +kernel

theorem step117006 : Forces 13 101 11 [1,7,0,3,10,0,9,5,0,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e448314418834518828c2),(1,p 0x1964c4a04a4e448314418834518828c2)] ?_
  decide +kernel

theorem step186669 : Forces 13 101 12 [1,7,0,3,0,10,9,5,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step186670 : Forces 13 101 12 [1,7,11,3,0,10,9,5,0,0,2,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step186671 : Forces 13 101 12 [1,7,0,3,11,10,9,5,0,0,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step275079 : Forces 13 101 13 [1,7,0,3,0,10,9,5,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275080 : Forces 13 101 13 [1,7,12,3,0,10,9,5,11,0,2,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step275081 : Forces 13 101 13 [1,7,0,3,12,10,9,5,11,0,2,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step275082 : Forces 13 101 13 [1,7,0,3,0,10,9,5,11,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step186672 : Forces 13 101 12 [1,7,0,3,0,10,9,5,11,0,2,4] [] Required := by
  refine splitGap ?_ step275079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275080⟩, True.intro⟩, step275081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275083 : Forces 13 101 13 [1,7,0,3,0,10,9,5,0,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step275084 : Forces 13 101 13 [1,7,12,3,0,10,9,5,0,11,2,4] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step445397 : Forces 13 101 17 [1,7,0,3,12,10,9,5,0,11,2,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445398 : Forces 13 101 17 [1,7,16,3,12,10,9,5,0,11,2,4] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step445399 : Forces 13 101 17 [1,7,0,3,12,10,9,5,16,11,2,4] [] Required := by
  refine collision 3 7 7 11 34 ?_
  decide +kernel

theorem step434768 : Forces 13 101 16 [1,7,0,3,12,10,9,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step445397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409895 : Forces 13 101 15 [1,7,0,3,12,10,9,5,0,11,2,4] [] Required := by
  refine advance 3 5 ?_ step434768
  decide +kernel

theorem step361026 : Forces 13 101 14 [1,7,0,3,12,10,9,5,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step409895
  decide +kernel

theorem step275085 : Forces 13 101 13 [1,7,0,3,12,10,9,5,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361026
  decide +kernel

theorem step275086 : Forces 13 101 13 [1,7,0,3,0,10,9,5,12,11,2,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step186673 : Forces 13 101 12 [1,7,0,3,0,10,9,5,0,11,2,4] [] Required := by
  refine splitGap ?_ step275083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275084⟩, True.intro⟩, step275085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117007 : Forces 13 101 11 [1,7,0,3,0,10,9,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step186669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186670⟩, True.intro⟩, step186671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186672⟩, step186673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186674 : Forces 13 101 12 [1,7,0,3,0,0,9,5,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186675 : Forces 13 101 12 [1,7,11,3,0,0,9,5,10,0,2,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step186676 : Forces 13 101 12 [1,7,0,3,11,0,9,5,10,0,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step275087 : Forces 13 101 13 [1,7,0,3,0,11,9,5,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275088 : Forces 13 101 13 [1,7,12,3,0,11,9,5,10,0,2,4] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step275089 : Forces 13 101 13 [1,7,0,3,12,11,9,5,10,0,2,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step275090 : Forces 13 101 13 [1,7,0,3,0,11,9,5,10,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step186677 : Forces 13 101 12 [1,7,0,3,0,11,9,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step275087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275088⟩, True.intro⟩, step275089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186678 : Forces 13 101 12 [1,7,0,3,0,0,9,5,10,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step117008 : Forces 13 101 11 [1,7,0,3,0,0,9,5,10,0,2,4] [] Required := by
  refine splitGap ?_ step186674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186675⟩, True.intro⟩, step186676⟩, step186677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186679 : Forces 13 101 12 [1,7,0,3,0,0,9,5,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step186680 : Forces 13 101 12 [1,7,11,3,0,0,9,5,0,10,2,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step186681 : Forces 13 101 12 [1,7,0,3,11,0,9,5,0,10,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step361027 : Forces 13 101 14 [1,7,0,3,0,11,9,5,0,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361028 : Forces 13 101 14 [1,7,13,3,0,11,9,5,0,10,2,4] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step361029 : Forces 13 101 14 [1,7,0,3,13,11,9,5,0,10,2,4] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step361030 : Forces 13 101 14 [1,7,0,3,0,11,9,5,13,10,2,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step275091 : Forces 13 101 13 [1,7,0,3,0,11,9,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step361027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361028⟩, True.intro⟩, step361029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186682 : Forces 13 101 12 [1,7,0,3,0,11,9,5,0,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275091
  decide +kernel

theorem step186683 : Forces 13 101 12 [1,7,0,3,0,0,9,5,11,10,2,4] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step117009 : Forces 13 101 11 [1,7,0,3,0,0,9,5,0,10,2,4] [] Required := by
  refine splitGap ?_ step186679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186680⟩, True.intro⟩, step186681⟩, step186682⟩, True.intro⟩, True.intro⟩, step186683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63289 : Forces 13 101 10 [1,7,0,3,0,0,9,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step117004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117005⟩, True.intro⟩, step117006⟩, step117007⟩, True.intro⟩, True.intro⟩, step117008⟩, step117009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117010 : Forces 13 101 11 [1,7,0,3,0,0,0,5,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step117011 : Forces 13 101 11 [1,7,10,3,0,0,0,5,9,0,2,4] [] Required := by
  refine priced 5 [(1,p 0x325a924d13462902946)] ?_
  decide +kernel

theorem step117012 : Forces 13 101 11 [1,7,0,3,10,0,0,5,9,0,2,4] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c9314398834518828c2),(172,p 0x19314918a4134c731431882c518828c2)] ?_
  decide +kernel

theorem step186684 : Forces 13 101 12 [1,7,0,3,0,10,0,5,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step186685 : Forces 13 101 12 [1,7,11,3,0,10,0,5,9,0,2,4] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step186686 : Forces 13 101 12 [1,7,0,3,11,10,0,5,9,0,2,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step275092 : Forces 13 101 13 [1,7,0,3,0,10,11,5,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step361031 : Forces 13 101 14 [1,7,12,3,0,10,11,5,9,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step361032 : Forces 13 101 14 [1,7,12,3,13,10,11,5,9,0,2,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step361033 : Forces 13 101 14 [1,7,12,3,0,10,11,5,9,13,2,4] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step275093 : Forces 13 101 13 [1,7,12,3,0,10,11,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step361031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275094 : Forces 13 101 13 [1,7,0,3,12,10,11,5,9,0,2,4] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step275095 : Forces 13 101 13 [1,7,0,3,0,10,11,5,9,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186687 : Forces 13 101 12 [1,7,0,3,0,10,11,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step275092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275093⟩, True.intro⟩, step275094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186688 : Forces 13 101 12 [1,7,0,3,0,10,0,5,9,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step117013 : Forces 13 101 11 [1,7,0,3,0,10,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step186684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186685⟩, True.intro⟩, step186686⟩, True.intro⟩, step186687⟩, True.intro⟩, True.intro⟩, step186688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186689 : Forces 13 101 12 [1,7,0,3,0,0,10,5,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step186690 : Forces 13 101 12 [1,7,11,3,0,0,10,5,9,0,2,4] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step186691 : Forces 13 101 12 [1,7,0,3,11,0,10,5,9,0,2,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step275096 : Forces 13 101 13 [1,7,0,3,0,11,10,5,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step275097 : Forces 13 101 13 [1,7,12,3,0,11,10,5,9,0,2,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step275098 : Forces 13 101 13 [1,7,0,3,12,11,10,5,9,0,2,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step275099 : Forces 13 101 13 [1,7,0,3,0,11,10,5,9,12,2,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step186692 : Forces 13 101 12 [1,7,0,3,0,11,10,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step275096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275097⟩, True.intro⟩, step275098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186693 : Forces 13 101 12 [1,7,0,3,0,0,10,5,9,11,2,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step117014 : Forces 13 101 11 [1,7,0,3,0,0,10,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step186689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186690⟩, True.intro⟩, step186691⟩, step186692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117015 : Forces 13 101 11 [1,7,0,3,0,0,0,5,9,10,2,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step63290 : Forces 13 101 10 [1,7,0,3,0,0,0,5,9,0,2,4] [] Required := by
  refine splitGap ?_ step117010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117011⟩, True.intro⟩, step117012⟩, step117013⟩, step117014⟩, True.intro⟩, True.intro⟩, step117015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117016 : Forces 13 101 11 [1,7,0,3,0,0,0,5,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step117017 : Forces 13 101 11 [1,7,10,3,0,0,0,5,0,9,2,4] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step117018 : Forces 13 101 11 [1,7,0,3,10,0,0,5,0,9,2,4] [] Required := by
  refine priced 9996 [(345,p 0xc989417448314418834518828c2),(345,p 0xc989413448314418834518828c2),(344,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step275100 : Forces 13 101 13 [1,7,0,3,0,10,0,5,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step275101 : Forces 13 101 13 [1,7,12,3,0,10,0,5,0,9,2,4] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step275102 : Forces 13 101 13 [1,7,0,3,12,10,0,5,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step361034 : Forces 13 101 14 [1,7,0,3,0,10,12,5,0,9,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361035 : Forces 13 101 14 [1,7,13,3,0,10,12,5,0,9,2,4] [] Required := by
  refine priced 4 [(1,p 0x1725281a3148)] ?_
  decide +kernel

theorem step409896 : Forces 13 101 15 [1,7,0,3,13,10,12,5,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409897 : Forces 13 101 15 [1,7,14,3,13,10,12,5,0,9,2,4] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step409898 : Forces 13 101 15 [1,7,0,3,13,10,12,5,14,9,2,4] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step361036 : Forces 13 101 14 [1,7,0,3,13,10,12,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step409896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361037 : Forces 13 101 14 [1,7,0,3,0,10,12,5,13,9,2,4] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step275103 : Forces 13 101 13 [1,7,0,3,0,10,12,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step361034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361035⟩, True.intro⟩, step361036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275104 : Forces 13 101 13 [1,7,0,3,0,10,0,5,12,9,2,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step186694 : Forces 13 101 12 [1,7,0,3,0,10,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step275100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275101⟩, True.intro⟩, step275102⟩, True.intro⟩, step275103⟩, True.intro⟩, step275104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117019 : Forces 13 101 11 [1,7,0,3,0,10,0,5,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step186694
  decide +kernel

theorem step117020 : Forces 13 101 11 [1,7,0,3,0,0,10,5,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step117021 : Forces 13 101 11 [1,7,0,3,0,0,0,5,10,9,2,4] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step63291 : Forces 13 101 10 [1,7,0,3,0,0,0,5,0,9,2,4] [] Required := by
  refine splitGap ?_ step117016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117017⟩, True.intro⟩, step117018⟩, step117019⟩, step117020⟩, True.intro⟩, step117021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29720 : Forces 13 101 9 [1,7,0,3,0,0,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63286⟩, True.intro⟩, step63287⟩, step63288⟩, step63289⟩, True.intro⟩, step63290⟩, step63291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13678 : Forces 13 101 8 [1,7,0,3,0,0,0,5,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step29720
  decide +kernel

theorem step13679 : Forces 13 101 8 [1,0,7,3,0,0,0,5,0,0,2,4] [] Required := by
  refine priced 10002 [(206,p 0x659312832ba2414820a31a3082),(88,p 0x6593128269a2394818a3162882),(177,p 0x65931282699e314818a3162882),(88,p 0x65931282689e314818a3122082),(412,p 0x65725282689a294814a3122082),(470,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step13680 : Forces 13 101 8 [1,0,0,3,7,0,0,5,0,0,2,4] [] Required := by
  refine priced 10002 [(213,p 0x65931282e99062883106962882),(213,p 0x65931282699062883106962882),(212,p 0x65931282689062883105962882),(426,p 0x6592d282689062873105962882)] ?_
  decide +kernel

end Pure13L101
